import DrmFormal.UC.FPDPr
import DrmFormal.UC.Ideal
import DrmFormal.UC.Distance

/-!
# PDPr pós-quântico: protocolo, híbrido e simulador

Mesmo fluxo de π_HH, sobre um **esquema homomórfico abstrato** (`Scheme`):

* conteúdos, chaves e ciphertexts num grupo aditivo `D` (no reticulado, `ℤ^L`);
* hash `H : D →+ R` (no reticulado, `x ↦ A·x mod q`);
* chaves sorteadas de `κ` (no reticulado, a caixa `[-B, B]^L`);
* **checagens de norma**: `okM` (conteúdo válido), `okK` (chave), `okC` (ciphertext).

Mudanças em relação a π_HH, todas exigidas pelo reticulado:
1. o provedor honesto só provisiona conteúdo curto (`okM`);
2. o cliente, ao receber `c`, confere também `okC c`;
3. o mediador (e o ledger público) confere `okK k`;
4. o cliente, ao receber a chave, confere `H(c) = H_a + H(k)` **e** `okK k`.

`real` é o protocolo. `hyb` é o híbrido da prova, idêntico ao `real` exceto em dois
pontos, que são os do mundo ideal:
* com provedor honesto, o cliente só aceita do mediador corrompido a chave correta;
* com provedor corrompido e cliente honesto, uma liquidação ou liberação de chave cujo
  conteúdo `c - k` não é curto falha culpando o provedor, e uma segunda entrega devolve
  o conteúdo já entregue.
`hyb` e `real` diferem só no evento ruim `Bad`, que dá uma solução de SIS.
-/

namespace DrmFormal.PQ.PDPrL

open DrmFormal.UC DrmFormal.UC.PDPr

set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

/-- Esquema homomórfico com checagens de norma. -/
structure Scheme (D R : Type) [AddCommGroup D] [AddCommGroup R] where
  H   : D →+ R
  κ   : PMF D
  okM : D → Bool
  okK : D → Bool
  okC : D → Bool

/-! ## Interface do ambiente -/

inductive Kind (AssetId : Type) | req (a : AssetId) | ct | rcpt | bundle

inductive Leak (D R AssetId : Type)
  | sent       (src dst : Party) (kd : Kind AssetId)
  | recvCt     (c : D) (v : R)
  | recvRcpt   (v : R)
  | recvBundle (k : D) (vc vp : R)

inductive Post (D R : Type)
  | settled (k : D) (hc : R)
  | failed  (b : Party)

inductive POut (D : Type) | proof | content (m : D) | failed (b : Party)

inductive EOut (D R AssetId : Type)
  | out  (p : Party) (x : POut D)
  | pub  (x : Post D R)
  | leak (x : Leak D R AssetId)

inductive AOut (D R AssetId : Type)
  | pub  (x : Post D R)
  | leak (x : Leak D R AssetId)

def AOut.inj {D R AssetId : Type} : AOut D R AssetId → EOut D R AssetId
  | .pub x  => .pub x
  | .leak x => .leak x

inductive AdvCmd (D R AssetId : Type)
  | deliver
  | cRequest (a : AssetId)
  | cReceipt (v : R)
  | pSend    (c : D) (v : R)
  | pBundle  (k : D)
  | mSettle
  | mKey     (k : D)

abbrev PIn (D AssetId : Type) := PartyIn D AssetId

abbrev Input (D R AssetId : Type) := EIn Party (PIn D AssetId) (AdvCmd D R AssetId)

variable {D R : Type} [AddCommGroup D] [AddCommGroup R] [DecidableEq D] [DecidableEq R]
variable {AssetId : Type} [DecidableEq AssetId]
variable (S : Scheme D R) (catalog : AssetId → R) (corr : Corruption)

/-! ## Mundo real -/

inductive RPhase
  | idle | reqSent | reqRecv | ctSent | ctRecv | rcptSent | rcptRecv | bundleSent
  | mHas | settled | failed | refused
deriving DecidableEq, Repr

structure RSt (D R AssetId : Type) [AddCommGroup D] [AddCommGroup R] where
  phase    : RPhase := .idle
  aid      : Option AssetId := none
  m        : D := 0
  k        : D := 0
  c        : D := 0
  sigP     : R := 0
  sigC     : R := 0
  pProof   : Bool := false
  cContent : Bool := false
  blamed   : Option Party := none
  provPending : Bool := false

/-- Checagem do cliente sobre a chave liberada: linear **e** de norma. -/
def keyOk (s : RSt D R AssetId) (a : AssetId) (k : D) : Prop :=
  S.H s.c = catalog a + S.H k ∧ S.okK k = true

instance (s : RSt D R AssetId) (a : AssetId) (k : D) : Decidable (keyOk S catalog s a k) := by
  unfold keyOk; infer_instance

/-- Saídas da liquidação com chave `k`; `x` é o conteúdo entregue ao cliente honesto
(no protocolo, `x = c - k`). -/
def settleOut (s : RSt D R AssetId) (a : AssetId) (k x : D) : List (EOut D R AssetId) :=
  (if corr .provider then [] else [.out .provider .proof]) ++
  (if corr .client then []
   else if keyOk S catalog s a k then [.out .client (.content x)] else []) ++
  [.pub (.settled k s.sigP)]

def failOutR (b : Party) : List (EOut D R AssetId) :=
  (if corr .provider then [] else [.out .provider (.failed b)]) ++
  (if corr .client then [] else [.out .client (.failed b)]) ++
  [.pub (.failed b)]

/-- Liquidação com a chave do bundle. Com provedor corrompido, `m` registra (como
variável fantasma) o conteúdo `c - k` que o cliente obtém.

No híbrido (`strict`), com provedor corrompido e cliente honesto, a liquidação faz o
que o mundo ideal faz: se o cliente ainda não tem conteúdo e `c - k` não é curto,
falha culpando o provedor; se já tem (`m`), entrega `m` de novo. Fora do evento ruim
`pcBad` isso coincide com o protocolo. -/
def settle (strict : Bool) (s : RSt D R AssetId) (a : AssetId) :
    RSt D R AssetId × List (EOut D R AssetId) :=
  if strict ∧ corr .provider ∧ corr .client = false ∧ s.cContent = false ∧
      S.okM (s.c - s.k) = false then
    ({ s with phase := .failed, blamed := some .provider }, failOutR corr .provider)
  else if strict ∧ corr .provider ∧ corr .client = false ∧ s.cContent = true then
    ({ s with phase := .settled, pProof := true, cContent := true },
     settleOut S catalog corr s a s.k s.m)
  else
    ({ s with phase := .settled, pProof := true, cContent := true,
               m := if corr .provider then s.c - s.k else s.m },
     settleOut S catalog corr s a s.k (s.c - s.k))

/-- Mediador honesto: confere os recibos, o hash **e a norma** da chave. -/
def verify (strict : Bool) (s : RSt D R AssetId) : RSt D R AssetId × List (EOut D R AssetId) :=
  match s.aid with
  | none => (s, [])
  | some a =>
    if s.sigC ≠ s.sigP then
      ({ s with phase := .failed, blamed := some .client }, failOutR corr .client)
    else if s.sigP ≠ catalog a + S.H s.k ∨ S.okK s.k = false then
      ({ s with phase := .failed, blamed := some .provider }, failOutR corr .provider)
    else settle S catalog corr strict s a

/-- Regra do cliente honesto para a chave liberada por um mediador corrompido.
`strict` é o híbrido: com provedor honesto, só a chave correta é aceita. -/
def acceptKey (strict : Bool) (s : RSt D R AssetId) (a : AssetId) (k : D) : Prop :=
  keyOk S catalog s a k ∧ (strict = false ∨ corr .provider = true ∨ k = s.k)

instance (strict : Bool) (s : RSt D R AssetId) (a : AssetId) (k : D) :
    Decidable (acceptKey S catalog corr strict s a k) := by
  unfold acceptKey; infer_instance

noncomputable def rstep (strict : Bool) (s : RSt D R AssetId) :
    Input D R AssetId → PMF (RSt D R AssetId × List (EOut D R AssetId))
  | .party .client (.request a) =>
      PMF.pure <|
        if corr .client = false ∧ s.phase = .idle then
          ({ s with phase := .reqSent, aid := some a }, [.leak (.sent .client .provider (.req a))])
        else (s, [])
  | .party .provider (.provision m) =>
      match s.aid with
      | some a =>
        if corr .provider = false ∧ S.okM m = true ∧ S.H m = catalog a ∧ s.phase = .reqRecv then
          S.κ.map fun k =>
            ({ s with phase := .ctSent, m := m, k := k, c := m + k, sigP := S.H (m + k) },
             [.leak (.sent .provider .client .ct)])
        else if corr .provider = false ∧ S.okM m = true ∧ S.H m = catalog a ∧
            s.phase = .reqSent ∧ s.provPending = false then
          S.κ.map fun k =>
            ({ s with provPending := true, m := m, k := k, c := m + k, sigP := S.H (m + k) }, [])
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
            else if S.H s.c = s.sigP ∧ S.okC s.c = true then
              ({ s with phase := .rcptSent, sigC := S.H s.c }, [.leak (.sent .client .provider .rcpt)])
            else ({ s with phase := .refused }, [])
        | .rcptSent =>
            if corr .provider then ({ s with phase := .rcptRecv }, [.leak (.recvRcpt s.sigC)])
            else ({ s with phase := .bundleSent }, [.leak (.sent .provider .mediator .bundle)])
        | .bundleSent =>
            if corr .mediator then
              ({ s with phase := .mHas, cContent := s.cContent || corr .client },
               [.leak (.recvBundle s.k s.sigC s.sigP)])
            else verify S catalog corr strict s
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
          if corr .mediator ∧ s.phase = .mHas ∧ s.sigC = s.sigP ∧
              s.sigP = catalog a + S.H s.k ∧ S.okK s.k = true then
            settle S catalog corr strict s a
          else (s, [])
        | none => (s, [])
  | .adv (.mKey k) =>
      PMF.pure <|
        match s.aid with
        | some a =>
          if corr .mediator ∧ s.phase = .mHas ∧ corr .client = false ∧
              acceptKey S catalog corr strict s a k then
            if strict ∧ corr .provider ∧ s.cContent = true then
              ({ s with cContent := true }, [.out .client (.content s.m)])
            else if strict ∧ corr .provider ∧ S.okM (s.c - k) = false then
              ({ s with phase := .failed, blamed := some .provider }, failOutR corr .provider)
            else
              ({ s with cContent := true, m := if corr .provider then s.c - k else s.m },
               [.out .client (.content (s.c - k))])
          else (s, [])
        | none => (s, [])

/-- O protocolo PQ. -/
noncomputable def real : Machine (Input D R AssetId) (EOut D R AssetId) where
  St   := RSt D R AssetId
  init := {}
  step := rstep S catalog corr false

/-- O híbrido da prova. -/
noncomputable def hyb : Machine (Input D R AssetId) (EOut D R AssetId) where
  St   := RSt D R AssetId
  init := {}
  step := rstep S catalog corr true

/-- Evento ruim do provedor corrompido (cliente honesto): o conteúdo `c - k` que o
cliente obteria não é curto, ou difere do conteúdo já entregue `m`. Nos dois casos,
`c - k` é uma pré-imagem de `H_a` diferente da pré-imagem curta: uma colisão de `H`. -/
def pcBad (s : RSt D R AssetId) (k : D) : Prop :=
  corr .provider = true ∧ corr .client = false ∧
    ((s.cContent = false ∧ S.okM (s.c - k) = false) ∨ (s.cContent = true ∧ s.c - k ≠ s.m))

instance (s : RSt D R AssetId) (k : D) : Decidable (pcBad S corr s k) := by
  unfold pcBad; infer_instance

/-- **Evento ruim**: (1) com provedor honesto, o mediador corrompido libera uma chave
`k' ≠ k` que passa na checagem do cliente; (2) com provedor corrompido, uma liquidação
ou liberação de chave cai em `pcBad`. -/
def Bad (s : RSt D R AssetId) : Input D R AssetId → Prop
  | .adv .deliver => ∃ a, s.aid = some a ∧ s.phase = .bundleSent ∧ corr .mediator = false ∧
      s.sigC = s.sigP ∧ s.sigP = catalog a + S.H s.k ∧ S.okK s.k = true ∧ pcBad S corr s s.k
  | .adv .mSettle => ∃ a, s.aid = some a ∧ corr .mediator ∧ s.phase = .mHas ∧
      s.sigC = s.sigP ∧ s.sigP = catalog a + S.H s.k ∧ S.okK s.k = true ∧ pcBad S corr s s.k
  | .adv (.mKey k) => ∃ a, s.aid = some a ∧ corr .mediator ∧ s.phase = .mHas ∧
      corr .client = false ∧ keyOk S catalog s a k ∧
      ((corr .provider = false ∧ k ≠ s.k) ∨ pcBad S corr s k)
  | _ => False

theorem settle_eq (s : RSt D R AssetId) (a : AssetId) (h : ¬ pcBad S corr s s.k) :
    settle S catalog corr true s a = settle S catalog corr false s a := by
  unfold settle
  by_cases hP : corr .provider = true
  · by_cases hC : corr .client = true
    · simp [hP, hC]
    · have hC' : corr .client = false := by simpa using hC
      cases hc : s.cContent
      · have hm : S.okM (s.c - s.k) = true := by
          by_contra hm; exact h ⟨hP, hC', Or.inl ⟨hc, by simpa using hm⟩⟩
        simp [hP, hC', hc, hm]
      · have e : s.c - s.k = s.m := by
          by_contra e; exact h ⟨hP, hC', Or.inr ⟨hc, e⟩⟩
        simp [hP, hC', hc, e]
  · simp [hP]

/-- `real` e `hyb` diferem só no evento ruim. -/
theorem step_eq_of_not_bad (s : RSt D R AssetId) (i : Input D R AssetId)
    (h : ¬ Bad S catalog corr s i) : rstep S catalog corr true s i = rstep S catalog corr false s i := by
  rcases i with ⟨p, x⟩ | a
  · rcases p <;> rcases x <;> rfl
  · rcases a with _ | _ | _ | _ | _ | _ | k
    all_goals simp only [rstep]
    all_goals try rfl
    · -- deliver
      congr 1
      rcases hph : s.phase <;> try rfl
      simp only
      by_cases hM : corr .mediator = true
      · simp [hM]
      · simp only [hM, Bool.false_eq_true, ite_false, verify]
        rcases ha : s.aid with _ | a
        · rfl
        · simp only
          by_cases h1 : s.sigC ≠ s.sigP
          · simp [h1]
          · by_cases h2 : s.sigP ≠ catalog a + S.H s.k ∨ S.okK s.k = false
            · simp [h1, h2]
            · simp only [h1, h2, if_false]
              apply settle_eq
              intro hb; apply h
              simp only [not_not, not_or, Bool.not_eq_false] at h1 h2
              exact ⟨a, ha, hph, by simpa using hM, h1, h2.1, h2.2, hb⟩
    · -- mSettle
      congr 1
      rcases ha : s.aid with _ | a
      · rfl
      · simp only
        split_ifs with hc
        · apply settle_eq
          intro hb; exact h ⟨a, ha, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, hb⟩
        · rfl
    · -- mKey
      congr 1
      rcases ha : s.aid with _ | a
      · rfl
      · simp only
        by_cases hb : corr .mediator ∧ s.phase = .mHas ∧ corr .client = false ∧ keyOk S catalog s a k
        · obtain ⟨h1, h2, h3, h4⟩ := hb
          by_cases hP : corr .provider = true
          · have hpc : ¬ pcBad S corr s k := fun hp => h ⟨a, ha, h1, h2, h3, h4, Or.inr hp⟩
            cases hc : s.cContent
            · have hm : S.okM (s.c - k) = true := by
                by_contra hm; exact hpc ⟨hP, h3, Or.inl ⟨hc, by simpa using hm⟩⟩
              simp [acceptKey, h1, h2, h3, h4, hP, hc, hm]
            · have e : s.c - k = s.m := by
                by_contra e; exact hpc ⟨hP, h3, Or.inr ⟨hc, e⟩⟩
              simp [acceptKey, h1, h2, h3, h4, hP, hc, e]
          · have : k = s.k := by
              by_contra hk
              exact h ⟨a, ha, h1, h2, h3, h4, Or.inl ⟨by simpa using hP, hk⟩⟩
            simp [acceptKey, this, hP, h1, h2, h3, h4]
        · have e1 : ¬ (corr .mediator = true ∧ s.phase = .mHas ∧ corr .client = false ∧
              acceptKey S catalog corr true s a k) :=
            fun hh => hb ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩
          have e2 : ¬ (corr .mediator = true ∧ s.phase = .mHas ∧ corr .client = false ∧
              acceptKey S catalog corr false s a k) :=
            fun hh => hb ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩
          simp only [if_neg e1, if_neg e2]

/-! ## Mundo ideal -/

/-- `F_PDPr` com `tag(m) = H(m)` para conteúdo curto: conteúdo válido é uma
pré-imagem curta da entrada do catálogo. -/
def params : Params D AssetId (Option R) :=
  ⟨fun a => some (catalog a), fun m => if S.okM m then some (S.H m) else none⟩

def Fpdpr : Functionality (In D AssetId) (Out D AssetId) where
  St   := St D AssetId
  init := {}
  step := PDPr.step (params S catalog) corr

def route : Out D AssetId → EOut D R AssetId ⊕ Out D AssetId
  | ⟨.party p, .proof⟩     => .inl (.out p .proof)
  | ⟨.party p, .content m⟩ => .inl (.out p (.content m))
  | ⟨.party p, .failed b⟩  => .inl (.out p (.failed b))
  | o                      => .inr o

def toF (p : Party) (x : PIn D AssetId) : In D AssetId := .party p x

def simOk : In D AssetId → Bool
  | .party p _ => corr p
  | .adv _     => true

structure SSt (D R AssetId : Type) [AddCommGroup D] [AddCommGroup R] where
  phase : RPhase := .idle
  aid   : Option AssetId := none
  k     : D := 0
  c     : D := 0
  sigP  : R := 0
  sigC  : R := 0
  mSeen : D := 0
  provPending : Bool := false

def SSt.keyOut (s : SSt D R AssetId) : D :=
  if corr .client ∧ corr .provider = false then s.c - s.mSeen else s.k

/-- Com cliente corrompido, o simulador sorteia `c ← κ`: é aqui que entra o
*noise flooding* (no real, `c = m + k` com `k ← κ`). -/
noncomputable def simLeak (s : SSt D R AssetId) :
    Out D AssetId → PMF (SSt D R AssetId × List (AOut D R AssetId))
  | ⟨_, .requested a⟩ =>
      PMF.pure ({ s with phase := .reqSent, aid := some a }, [.leak (.sent .client .provider (.req a))])
  | ⟨_, .provisioned a⟩ =>
      if corr .provider then PMF.pure (s, [])
      else if corr .client then
        S.κ.map fun c =>
          if s.phase = .reqRecv then
            ({ s with phase := .ctSent, c := c, sigP := S.H c }, [.leak (.sent .provider .client .ct)])
          else ({ s with provPending := true, c := c, sigP := S.H c }, [])
      else
        S.κ.map fun k =>
          if s.phase = .reqRecv then
            ({ s with phase := .ctSent, k := k, sigP := catalog a + S.H k },
             [.leak (.sent .provider .client .ct)])
          else ({ s with provPending := true, k := k, sigP := catalog a + S.H k }, [])
  | ⟨_, .content m⟩ =>
      if corr .mediator ∧ s.phase = .bundleSent then
        PMF.pure ({ s with phase := .mHas, mSeen := m }, [.leak (.recvBundle (s.c - m) s.sigC s.sigP)])
      else PMF.pure ({ s with mSeen := m }, [])
  | ⟨_, .settled⟩ => PMF.pure ({ s with phase := .settled }, [.pub (.settled (s.keyOut corr) s.sigP)])
  | ⟨.pub, .failed b⟩ => PMF.pure ({ s with phase := .failed }, [.pub (.failed b)])
  | _ => PMF.pure (s, [])

def settleIns (s : SSt D R AssetId) : List (In D AssetId) :=
  if corr .client then [.adv .forceSettle]
  else [.party .provider (.provision (s.c - s.k)), .adv .release]

noncomputable def simAdv (s : SSt D R AssetId) :
    AdvCmd D R AssetId → PMF (SSt D R AssetId × List (AOut D R AssetId) × List (In D AssetId))
  | .deliver =>
      PMF.pure <|
        match s.phase with
        | .reqSent =>
            if s.provPending then ({ s with phase := .ctSent }, [.leak (.sent .provider .client .ct)], [])
            else ({ s with phase := .reqRecv }, [], [])
        | .ctSent =>
            if corr .client then ({ s with phase := .ctRecv }, [.leak (.recvCt s.c s.sigP)], [])
            else if corr .provider then
              if S.H s.c = s.sigP ∧ S.okC s.c = true then
                ({ s with phase := .rcptSent, sigC := S.H s.c }, [.leak (.sent .client .provider .rcpt)], [])
              else ({ s with phase := .refused }, [], [])
            else ({ s with phase := .rcptSent, sigC := s.sigP }, [.leak (.sent .client .provider .rcpt)], [])
        | .rcptSent =>
            if corr .provider then ({ s with phase := .rcptRecv }, [.leak (.recvRcpt s.sigC)], [])
            else ({ s with phase := .bundleSent }, [.leak (.sent .provider .mediator .bundle)], [])
        | .bundleSent =>
            if corr .mediator then
              if corr .client ∧ corr .provider = false then (s, [], [.adv .contentOnly])
              else ({ s with phase := .mHas }, [.leak (.recvBundle s.k s.sigC s.sigP)], [])
            else
              match s.aid with
              | none => (s, [], [])
              | some a =>
                if s.sigC ≠ s.sigP then (s, [], [.adv (.abort .client)])
                else if corr .provider then
                  if s.sigP ≠ catalog a + S.H s.k ∨ S.okK s.k = false then
                    (s, [], [.adv (.abort .provider)])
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
              (corr .provider = false ∨ (s.sigP = catalog a + S.H s.k ∧ S.okK s.k = true)) then
            (s, [], if corr .provider then settleIns corr s else [.adv .release])
          else (s, [], [])
        | none => (s, [], [])
  | .mKey k =>
      PMF.pure <|
        match s.aid with
        | some a =>
          if corr .mediator ∧ s.phase = .mHas ∧ corr .client = false ∧
              s.sigP = catalog a + S.H k ∧ S.okK k = true ∧ (corr .provider = true ∨ k = s.k) then
            (s, [], if corr .provider then
                [.party .provider (.provision (s.c - k)), .adv .contentOnly]
              else [.adv .contentOnly])
          else (s, [], [])
        | none => (s, [], [])

noncomputable def sim : Simulator (AdvCmd D R AssetId) (In D AssetId) (Out D AssetId) (AOut D R AssetId) where
  St     := SSt D R AssetId
  init   := {}
  onAdv  := simAdv S catalog corr
  onLeak := simLeak S catalog corr

noncomputable def ideal : Machine (Input D R AssetId) (EOut D R AssetId) :=
  idealWorld (Fpdpr S catalog corr) (sim S catalog corr) AOut.inj route toF (simOk corr) corr

end DrmFormal.PQ.PDPrL
