import DrmFormal.UC.FPDPr
import DrmFormal.UC.Ideal
import DrmFormal.UC.Emulation
import DrmFormal.Mathlib.HomHashZMod

/-!
# Protocolo real π_HH e simulador

Protocolo PDPr com Homomorphic Hiding, **na versão revisada**:

1. C → P : `req(aid)`                                 (canal seguro `F_SC`)
2. P     : `HH(m) = HH_aid`? sorteia `k ← ℤ_q`, `c := m + k`
   P → C : `c`, `σ_P = Sign_P(HH(c))`                 (canal seguro)
3. C     : confere `HH(c) = σ_P`, assina `σ_C = Sign_C(HH(c))`
   C → P : `σ_C`                                      (canal seguro)
4. P → M : `(σ_C, σ_P, k)`                            (canal seguro)
5. M     : se `σ_C ≠ σ_P`, culpa C; se `σ_P ≠ HH_aid · HH(k)`, culpa P;
           senão publica `settled(k, σ_P)` no ledger.
6. P     : lê o ledger e obtém a prova de entrega.
   C     : lê `k` do ledger, **confere `HH(c) = HH_aid · HH(k)`**, sai com `c − k`.

Mudanças em relação ao artigo, todas motivadas pela análise:
* `σ_P` (o provedor assina o que enviou), para permitir a atribuição de culpa;
* aritmética em `ℤ_q` com `k` uniforme;
* o cliente confere a chave liberada, para não aceitar `k` errado de um mediador corrompido;
* o ledger é **publicamente verificável**: um mediador corrompido não publica
  liquidação inválida nem culpa falsa. Isso reflete "the blockchain as a whole will
  act as the mediator" do artigo.

## Modelo híbrido
* `F_SC`: o adversário vê só o tipo de cada mensagem e controla a entrega
  (`deliver`). Se o destinatário estiver corrompido, vê o conteúdo; se o remetente
  estiver corrompido, escolhe o conteúdo.
* `F_SIG`: assinaturas como registro ideal. Só o próprio signatário (ou o adversário,
  se ele estiver corrompido) define o valor assinado; os campos `sigP` e `sigC`
  do estado são esse registro.
* Ledger: as publicações `pub` são vistas por todos.

Uma sessão. A rede tem no máximo uma mensagem em trânsito, já que o protocolo é
sequencial.
-/

namespace DrmFormal.UC.PDPrHH

open DrmFormal.UC DrmFormal.UC.PDPr DrmFormal.ZModHH

set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

/-! ## Interface do ambiente (igual nos dois mundos) -/

inductive Kind (AssetId : Type) | req (a : AssetId) | ct | rcpt | bundle

/-- O que o adversário vê da rede. -/
inductive Leak (q : ℕ) (G AssetId : Type)
  | sent       (src dst : Party) (kd : Kind AssetId)
  | recvCt     (c : ZMod q) (v : G)
  | recvRcpt   (v : G)
  | recvBundle (k : ZMod q) (vc vp : G)

/-- Publicações no ledger. -/
inductive Post (q : ℕ) (G : Type)
  | settled (k : ZMod q) (hc : G)
  | failed  (b : Party)

/-- Saídas de partes honestas. -/
inductive POut (q : ℕ) | proof | content (m : ZMod q) | failed (b : Party)

inductive EOut (q : ℕ) (G AssetId : Type)
  | out  (p : Party) (x : POut q)
  | pub  (x : Post q G)
  | leak (x : Leak q G AssetId)

/-- O que o simulador pode produzir: a visão do adversário e o ledger, **nunca**
saídas de partes honestas. -/
inductive AOut (q : ℕ) (G AssetId : Type)
  | pub  (x : Post q G)
  | leak (x : Leak q G AssetId)

def AOut.inj : AOut q G AssetId → EOut q G AssetId
  | .pub x  => .pub x
  | .leak x => .leak x

/-- Comandos do adversário dummy, no vocabulário do protocolo real. -/
inductive AdvCmd (q : ℕ) (G AssetId : Type)
  | deliver
  | cRequest (a : AssetId)
  | cReceipt (v : G)
  | pSend    (c : ZMod q) (v : G)
  | pBundle  (k : ZMod q)
  | mSettle
  | mKey     (k : ZMod q)

abbrev PIn (q : ℕ) (AssetId : Type) := PartyIn (ZMod q) AssetId

abbrev Input (q : ℕ) (G AssetId : Type) := EIn Party (PIn q AssetId) (AdvCmd q G AssetId)

variable {G : Type} [Group G] [DecidableEq G] {q : ℕ} [NeZero q]
variable {AssetId : Type} [DecidableEq AssetId]
variable (g : G) (catalog : AssetId → G) (corr : Corruption)

/-! ## Mundo real -/

inductive RPhase
  | idle | reqSent | reqRecv | ctSent | ctRecv | rcptSent | rcptRecv | bundleSent
  | mHas | settled | failed | refused
deriving DecidableEq, Repr

structure RSt (q : ℕ) (G AssetId : Type) [Group G] where
  phase    : RPhase := .idle
  aid      : Option AssetId := none
  m        : ZMod q := 0
  k        : ZMod q := 0
  c        : ZMod q := 0
  sigP     : G := 1
  sigC     : G := 1
  pProof   : Bool := false
  cContent : Bool := false
  blamed   : Option Party := none
  /-- P já recebeu `provision m` e sorteou `k`, mas ainda espera o pedido de C chegar. -/
  provPending : Bool := false

/-- Liquidação com a chave `k`: prova para P, conteúdo para C (se ele conferir a
chave) e a publicação no ledger. -/
def settleOut (s : RSt q G AssetId) (a : AssetId) (k : ZMod q) : List (EOut q G AssetId) :=
  (if corr .provider then [] else [.out .provider .proof]) ++
  (if corr .client then []
   else if HH g s.c = catalog a * HH g k then [.out .client (.content (s.c - k))] else []) ++
  [.pub (.settled k s.sigP)]

/-- Falha com culpa de `b`, publicada no ledger e lida pelas partes honestas. -/
def failOutR (b : Party) : List (EOut q G AssetId) :=
  (if corr .provider then [] else [.out .provider (.failed b)]) ++
  (if corr .client then [] else [.out .client (.failed b)]) ++
  [.pub (.failed b)]

/-- Verificação feita pelo mediador honesto ao receber o pacote. -/
def verify (s : RSt q G AssetId) : RSt q G AssetId × List (EOut q G AssetId) :=
  match s.aid with
  | none => (s, [])
  | some a =>
    if s.sigC ≠ s.sigP then
      ({ s with phase := .failed, blamed := some .client }, failOutR corr .client)
    else if s.sigP ≠ catalog a * HH g s.k then
      ({ s with phase := .failed, blamed := some .provider }, failOutR corr .provider)
    else
      ({ s with phase := .settled, pProof := true, cContent := true }, settleOut g catalog corr s a s.k)

/-- Transição do mundo real. -/
noncomputable def realStep (s : RSt q G AssetId) :
    Input q G AssetId → PMF (RSt q G AssetId × List (EOut q G AssetId))
  | .party .client (.request a) =>
      PMF.pure <|
        if corr .client = false ∧ s.phase = .idle then
          ({ s with phase := .reqSent, aid := some a }, [.leak (.sent .client .provider (.req a))])
        else (s, [])
  | .party .provider (.provision m) =>
      match s.aid with
      | some a =>
        if corr .provider = false ∧ HH g m = catalog a ∧ s.phase = .reqRecv then
          (unif (ZMod q)).map fun k =>
            ({ s with phase := .ctSent, m := m, k := k, c := m + k, sigP := HH g (m + k) },
             [.leak (.sent .provider .client .ct)])
        else if corr .provider = false ∧ HH g m = catalog a ∧ s.phase = .reqSent ∧
            s.provPending = false then
          (unif (ZMod q)).map fun k =>
            ({ s with provPending := true, m := m, k := k, c := m + k, sigP := HH g (m + k) }, [])
        else PMF.pure (s, [])
      | none => PMF.pure (s, [])
  | .party _ _ => PMF.pure (s, [])
  | .adv .deliver =>
      PMF.pure <|
        match s.phase with
        | .reqSent =>
            if s.provPending then ({ s with phase := .ctSent }, [.leak (.sent .provider .client .ct)])
            else ({ s with phase := .reqRecv }, [])
        | .ctSent =>
            if corr .client then ({ s with phase := .ctRecv }, [.leak (.recvCt s.c s.sigP)])
            else if HH g s.c = s.sigP then
              ({ s with phase := .rcptSent, sigC := HH g s.c }, [.leak (.sent .client .provider .rcpt)])
            else ({ s with phase := .refused }, [])
        | .rcptSent =>
            if corr .provider then ({ s with phase := .rcptRecv }, [.leak (.recvRcpt s.sigC)])
            else ({ s with phase := .bundleSent }, [.leak (.sent .provider .mediator .bundle)])
        | .bundleSent =>
            if corr .mediator then
              -- com cliente e mediador corrompidos, a coalizão passa a ter `c` e `k`,
              -- logo o conteúdo (variável fantasma `cContent`)
              ({ s with phase := .mHas, cContent := s.cContent || corr .client },
               [.leak (.recvBundle s.k s.sigC s.sigP)])
            else verify g catalog corr s
        | _ => (s, [])
  | .adv (.cRequest a) =>
      PMF.pure <|
        if corr .client ∧ s.phase = .idle then
          ({ s with phase := .reqSent, aid := some a }, [.leak (.sent .client .provider (.req a))])
        else (s, [])
  | .adv (.cReceipt v) =>
      PMF.pure <|
        if corr .client ∧ s.phase = .ctRecv then
          ({ s with phase := .rcptSent, sigC := v }, [.leak (.sent .client .provider .rcpt)])
        else (s, [])
  | .adv (.pSend c v) =>
      PMF.pure <|
        if corr .provider ∧ s.phase = .reqRecv then
          ({ s with phase := .ctSent, c := c, sigP := v }, [.leak (.sent .provider .client .ct)])
        else (s, [])
  | .adv (.pBundle k) =>
      PMF.pure <|
        if corr .provider ∧ s.phase = .rcptRecv then
          ({ s with phase := .bundleSent, k := k }, [.leak (.sent .provider .mediator .bundle)])
        else (s, [])
  | .adv .mSettle =>
      PMF.pure <|
        match s.aid with
        | some a =>
          if corr .mediator ∧ s.phase = .mHas ∧ s.sigC = s.sigP ∧ s.sigP = catalog a * HH g s.k then
            ({ s with phase := .settled, pProof := true, cContent := true }, settleOut g catalog corr s a s.k)
          else (s, [])
        | none => (s, [])
  | .adv (.mKey k) =>
      PMF.pure <|
        match s.aid with
        | some a =>
          if corr .mediator ∧ s.phase = .mHas ∧ corr .client = false ∧
              HH g s.c = catalog a * HH g k then
            -- variável fantasma: com provedor corrompido, `m` passa a guardar o
            -- conteúdo efetivamente entregue
            ({ s with cContent := true, m := if corr .provider then s.c - k else s.m },
             [.out .client (.content (s.c - k))])
          else (s, [])
        | none => (s, [])

noncomputable def real : Machine (Input q G AssetId) (EOut q G AssetId) where
  St   := RSt q G AssetId
  init := {}
  step := realStep g catalog corr

/-! ## Mundo ideal -/

/-- `F_PDPr` com `tag = HH` e o catálogo público. -/
def params : Params (ZMod q) AssetId G := ⟨catalog, HH g⟩

def Fpdpr : Functionality (In (ZMod q) AssetId) (Out (ZMod q) AssetId) where
  St   := St (ZMod q) AssetId
  init := {}
  step := step (params g catalog) corr

/-- Roteamento: saídas de `F` para partes honestas vão ao ambiente; o resto vai a `S`. -/
def route : Out (ZMod q) AssetId → EOut q G AssetId ⊕ Out (ZMod q) AssetId
  | ⟨.party p, .proof⟩     => .inl (.out p .proof)
  | ⟨.party p, .content m⟩ => .inl (.out p (.content m))
  | ⟨.party p, .failed b⟩  => .inl (.out p (.failed b))
  | o                      => .inr o

def toF (p : Party) (x : PIn q AssetId) : In (ZMod q) AssetId := .party p x

/-- O simulador só fala por partes corrompidas ou pela interface do adversário. -/
def simOk : In (ZMod q) AssetId → Bool
  | .party p _ => corr p
  | .adv _     => true

/-- Estado do simulador. Ele espelha a fase do protocolo real e guarda só valores
que pode conhecer: os que ele mesmo sorteou, os que o adversário lhe deu e os que
`F` vazou. -/
structure SSt (q : ℕ) (G AssetId : Type) [Group G] where
  phase : RPhase := .idle
  aid   : Option AssetId := none
  k     : ZMod q := 0
  c     : ZMod q := 0
  sigP  : G := 1
  sigC  : G := 1
  mSeen : ZMod q := 0
  provPending : Bool := false

/-- Chave a publicar na liquidação. Com cliente corrompido e provedor honesto, o
simulador nunca soube `k`: ele o reconstrói como `c − m`, com `m` vazado por `F`
ao cliente corrompido no momento da liberação. -/
def SSt.keyOut (s : SSt q G AssetId) : ZMod q :=
  if corr .client ∧ corr .provider = false then s.c - s.mSeen else s.k

/-- Reação do simulador a cada vazamento de `F`. -/
noncomputable def simLeak (s : SSt q G AssetId) :
    Out (ZMod q) AssetId → PMF (SSt q G AssetId × List (AOut q G AssetId))
  | ⟨_, .requested a⟩ =>
      PMF.pure ({ s with phase := .reqSent, aid := some a }, [.leak (.sent .client .provider (.req a))])
  | ⟨_, .provisioned a⟩ =>
      if corr .provider then PMF.pure (s, [])
      else if corr .client then
        (unif (ZMod q)).map fun c =>
          if s.phase = .reqRecv then
            ({ s with phase := .ctSent, c := c, sigP := HH g c }, [.leak (.sent .provider .client .ct)])
          else ({ s with provPending := true, c := c, sigP := HH g c }, [])
      else
        (unif (ZMod q)).map fun k =>
          if s.phase = .reqRecv then
            ({ s with phase := .ctSent, k := k, sigP := catalog a * HH g k },
             [.leak (.sent .provider .client .ct)])
          else ({ s with provPending := true, k := k, sigP := catalog a * HH g k }, [])
  | ⟨_, .content m⟩ =>
      -- coalizão cliente + mediador: ao receber o pacote, o mediador vê `k = c − m`
      if corr .mediator ∧ s.phase = .bundleSent then
        PMF.pure ({ s with phase := .mHas, mSeen := m }, [.leak (.recvBundle (s.c - m) s.sigC s.sigP)])
      else PMF.pure ({ s with mSeen := m }, [])
  | ⟨_, .settled⟩ => PMF.pure ({ s with phase := .settled }, [.pub (.settled (s.keyOut corr) s.sigP)])
  | ⟨.pub, .failed b⟩ => PMF.pure ({ s with phase := .failed }, [.pub (.failed b)])
  | _ => PMF.pure (s, [])

/-- Entradas para `F` na liquidação com provedor corrompido: provisiona em nome dele o
conteúdo `c − k` e libera; se o cliente também estiver corrompido, não há conteúdo
a garantir e o simulador usa `forceSettle`. -/
def settleIns (s : SSt q G AssetId) : List (In (ZMod q) AssetId) :=
  if corr .client then [.adv .forceSettle]
  else [.party .provider (.provision (s.c - s.k)), .adv .release]

/-- Reação do simulador a cada comando do adversário: atualiza a sua cópia do
protocolo, responde ao ambiente e, quando é o caso, aciona `F`. -/
noncomputable def simAdv (s : SSt q G AssetId) :
    AdvCmd q G AssetId →
      PMF (SSt q G AssetId × List (AOut q G AssetId) × List (In (ZMod q) AssetId))
  | .deliver =>
      PMF.pure <|
        match s.phase with
        | .reqSent =>
            if s.provPending then ({ s with phase := .ctSent }, [.leak (.sent .provider .client .ct)], [])
            else ({ s with phase := .reqRecv }, [], [])
        | .ctSent =>
            if corr .client then ({ s with phase := .ctRecv }, [.leak (.recvCt s.c s.sigP)], [])
            else if corr .provider then
              if HH g s.c = s.sigP then
                ({ s with phase := .rcptSent, sigC := HH g s.c }, [.leak (.sent .client .provider .rcpt)], [])
              else ({ s with phase := .refused }, [], [])
            else ({ s with phase := .rcptSent, sigC := s.sigP }, [.leak (.sent .client .provider .rcpt)], [])
        | .rcptSent =>
            if corr .provider then ({ s with phase := .rcptRecv }, [.leak (.recvRcpt s.sigC)], [])
            else ({ s with phase := .bundleSent }, [.leak (.sent .provider .mediator .bundle)], [])
        | .bundleSent =>
            if corr .mediator then
              if corr .client ∧ corr .provider = false then
                -- o simulador não conhece `k`: pede o conteúdo a `F` (o mediador está
                -- corrompido) e revela `k = c − m` quando `F` responder
                (s, [], [.adv .contentOnly])
              else ({ s with phase := .mHas }, [.leak (.recvBundle s.k s.sigC s.sigP)], [])
            else
              match s.aid with
              | none => (s, [], [])
              | some a =>
                if s.sigC ≠ s.sigP then (s, [], [.adv (.abort .client)])
                else if corr .provider then
                  if s.sigP ≠ catalog a * HH g s.k then (s, [], [.adv (.abort .provider)])
                  else (s, [], settleIns corr s)
                else (s, [], [.adv .release])
        | _ => (s, [], [])
  | .cRequest a =>
      PMF.pure <| if corr .client then (s, [], [.party .client (.request a)]) else (s, [], [])
  | .cReceipt v =>
      PMF.pure <|
        if corr .client ∧ s.phase = .ctRecv then
          ({ s with phase := .rcptSent, sigC := v }, [.leak (.sent .client .provider .rcpt)], [])
        else (s, [], [])
  | .pSend c v =>
      PMF.pure <|
        if corr .provider ∧ s.phase = .reqRecv then
          ({ s with phase := .ctSent, c := c, sigP := v }, [.leak (.sent .provider .client .ct)], [])
        else (s, [], [])
  | .pBundle k =>
      PMF.pure <|
        if corr .provider ∧ s.phase = .rcptRecv then
          ({ s with phase := .bundleSent, k := k }, [.leak (.sent .provider .mediator .bundle)], [])
        else (s, [], [])
  | .mSettle =>
      PMF.pure <|
        match s.aid with
        | some a =>
          if corr .mediator ∧ s.phase = .mHas ∧ s.sigC = s.sigP ∧
              (corr .provider = false ∨ s.sigP = catalog a * HH g s.k) then
            (s, [], if corr .provider then settleIns corr s else [.adv .release])
          else (s, [], [])
        | none => (s, [], [])
  | .mKey k =>
      PMF.pure <|
        match s.aid with
        | some a =>
          if corr .mediator ∧ s.phase = .mHas ∧ corr .client = false ∧
              s.sigP = catalog a * HH g k then
            (s, [], if corr .provider then
                [.party .provider (.provision (s.c - k)), .adv .contentOnly]
              else [.adv .contentOnly])
          else (s, [], [])
        | none => (s, [], [])

noncomputable def sim : Simulator (AdvCmd q G AssetId) (In (ZMod q) AssetId)
    (Out (ZMod q) AssetId) (AOut q G AssetId) where
  St     := SSt q G AssetId
  init   := {}
  onAdv  := simAdv g catalog corr
  onLeak := simLeak g catalog corr

noncomputable def ideal : Machine (Input q G AssetId) (EOut q G AssetId) :=
  idealWorld (Fpdpr g catalog corr) (sim g catalog corr) AOut.inj route toF (simOk corr) corr

end DrmFormal.UC.PDPrHH
