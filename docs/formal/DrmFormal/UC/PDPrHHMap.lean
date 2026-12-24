import DrmFormal.UC.PDPrHH

/-!
# Mapa de estados real → ideal

`f` leva um estado do mundo real ao par (estado de `F_PDPr`, estado do simulador).
É genérico no padrão de corrupção `corr`. Ele **esquece** o que o simulador não
pode saber:
* a chave `k` sorteada pelo provedor honesto, quando o cliente está corrompido
  (o simulador guarda `c`, que é o que o adversário viu);
* o ciphertext `c`, quando cliente e provedor são honestos (o simulador guarda só `k`).
-/

namespace DrmFormal.UC.PDPrHH

open DrmFormal.UC DrmFormal.UC.PDPr DrmFormal.ZModHH

variable {G : Type} [Group G] [DecidableEq G] {q : ℕ} [NeZero q]
variable {AssetId : Type} [DecidableEq AssetId]
variable (corr : Corruption)

/-- Fases em que o ciphertext já existe (provedor já agiu). -/
def RPhase.afterCt : RPhase → Bool
  | .ctSent | .ctRecv | .rcptSent | .rcptRecv | .bundleSent | .mHas | .settled | .failed
  | .refused => true
  | _ => false

/-- Fases em que o recibo do cliente já existe. -/
def RPhase.afterRcpt : RPhase → Bool
  | .rcptSent | .rcptRecv | .bundleSent | .mHas | .settled | .failed => true
  | _ => false

def Fph (s : RSt q G AssetId) : Phase :=
  if corr .provider then
    match s.phase with
    | .idle => .idle
    | .settled | .failed => .done
    | .mHas => if s.cContent ∧ corr .client = false then .provisioned else .requested
    | _ => .requested
  else
    match s.phase with
    | .idle => .idle
    | .reqSent => if s.provPending then .provisioned else .requested
    | .reqRecv | .refused => .requested
    | .settled | .failed => .done
    | _ => .provisioned

def Fcontent (s : RSt q G AssetId) : Option (ZMod q) :=
  if corr .provider then
    if corr .client then none
    else
      match s.phase with
      | .settled => some (s.c - s.k)
      | .mHas => if s.cContent then some s.m else none
      | _ => none
  else
    match s.phase with
    | .idle | .reqRecv | .refused => none
    | .reqSent => if s.provPending then some s.m else none
    | _ => some s.m

def fF (s : RSt q G AssetId) : St (ZMod q) AssetId where
  phase       := Fph corr s
  aid         := s.aid
  content     := Fcontent corr s
  pHasProof   := if corr .provider ∧ corr .client then false else s.pProof
  cHasContent := if corr .provider ∧ corr .client then false else s.cContent
  blamed      := s.blamed

def fS (s : RSt q G AssetId) : SSt q G AssetId where
  phase := s.phase
  aid   := s.aid
  k     := if corr .client ∧ corr .provider = false then 0 else s.k
  c     := if corr .client ∨ corr .provider then s.c else 0
  sigP  := s.sigP
  sigC  := s.sigC
  mSeen := if corr .client ∧ corr .provider = false ∧
      (s.phase = .settled ∨ (corr .mediator ∧ s.phase = .mHas)) then s.m else 0
  provPending := s.provPending

def fmap (s : RSt q G AssetId) : St (ZMod q) AssetId × SSt q G AssetId := (fF corr s, fS corr s)

end DrmFormal.UC.PDPrHH
