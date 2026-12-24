import DrmFormal.PQ.PDPrL

/-!
# Mapa de estados e invariante do PDPr pós-quântico (provedor honesto)

O mapa é o de π_HH restrito ao provedor honesto. O invariante acrescenta as
checagens de norma: o conteúdo é curto (`okM`) e a chave sorteada passa em `okK`.
-/

namespace DrmFormal.PQ.PDPrL

open DrmFormal.UC DrmFormal.UC.PDPr

set_option linter.unusedSectionVars false

variable {D R : Type} [AddCommGroup D] [AddCommGroup R] [DecidableEq D] [DecidableEq R]
variable {AssetId : Type} [DecidableEq AssetId]
variable (S : Scheme D R) (catalog : AssetId → R) (corr : Corruption)

/-- Hipóteses sobre o esquema. No reticulado: `κ` só sorteia chaves curtas; conteúdo
curto mais chave curta dá ciphertext que passa na checagem do cliente; e o *flooding*
esconde conteúdos curtos a menos de `δ`. -/
structure Scheme.Good (S : Scheme D R) (δ : ENNReal) : Prop where
  key_ok   : ∀ k ∈ S.κ.support, S.okK k = true
  ct_ok    : ∀ m k, S.okM m = true → S.okK k = true → S.okC (m + k) = true
  flood    : ∀ m, S.okM m = true → dist₁ (S.κ.map (m + ·)) S.κ ≤ δ

def RPhase.afterCt : RPhase → Bool
  | .ctSent | .ctRecv | .rcptSent | .rcptRecv | .bundleSent | .mHas | .settled | .failed
  | .refused => true
  | _ => false

def RPhase.afterRcpt : RPhase → Bool
  | .rcptSent | .rcptRecv | .bundleSent | .mHas | .settled | .failed => true
  | _ => false

def Fph (s : RSt D R AssetId) : Phase :=
  match s.phase with
  | .idle => .idle
  | .reqSent => if s.provPending then .provisioned else .requested
  | .reqRecv | .refused => .requested
  | .settled | .failed => .done
  | _ => .provisioned

def Fcontent (s : RSt D R AssetId) : Option D :=
  match s.phase with
  | .idle | .reqRecv | .refused => none
  | .reqSent => if s.provPending then some s.m else none
  | _ => some s.m

def fF (s : RSt D R AssetId) : St D AssetId where
  phase       := Fph s
  aid         := s.aid
  content     := Fcontent s
  pHasProof   := s.pProof
  cHasContent := s.cContent
  blamed      := s.blamed

def fS (s : RSt D R AssetId) : SSt D R AssetId where
  phase := s.phase
  aid   := s.aid
  k     := if corr .client then 0 else s.k
  c     := if corr .client then s.c else 0
  sigP  := s.sigP
  sigC  := s.sigC
  mSeen := if corr .client ∧ (s.phase = .settled ∨ (corr .mediator ∧ s.phase = .mHas)) then s.m else 0
  provPending := s.provPending

def fmap (s : RSt D R AssetId) : St D AssetId × SSt D R AssetId := (fF s, fS corr s)

/-- Invariante, com provedor honesto. -/
def Inv (s : RSt D R AssetId) : Prop :=
  (s.phase = .idle → s.provPending = false) ∧
  (s.phase ≠ .idle → s.aid ≠ none) ∧
  (s.provPending = true ∨ s.phase.afterCt = true →
      ∃ a, s.aid = some a ∧ S.okM s.m = true ∧ S.H s.m = catalog a ∧ S.okK s.k = true ∧
        s.c = s.m + s.k ∧ s.sigP = S.H s.c) ∧
  (corr .client = false → s.phase.afterRcpt = true → s.sigC = S.H s.c ∧ s.sigP = S.H s.c) ∧
  (s.phase = .ctRecv → corr .client = true) ∧
  (s.phase ≠ .rcptRecv) ∧
  (s.phase = .mHas → corr .mediator = true) ∧
  (s.phase ≠ .refused) ∧
  (s.phase = .failed → corr .client = true) ∧
  (s.phase = .reqRecv → s.provPending = false)

theorem ct_facts {s : RSt D R AssetId} {a : AssetId} (hm : S.H s.m = catalog a)
    (hc : s.c = s.m + s.k) (hsig : s.sigP = S.H s.c) :
    s.sigP = catalog a + S.H s.k ∧ S.H s.c = catalog a + S.H s.k ∧ s.c - s.k = s.m := by
  have e : S.H s.c = catalog a + S.H s.k := by rw [hc, map_add, hm]
  exact ⟨hsig.trans e, e, by rw [hc]; abel⟩

/-- Troca de variável aproximada: `k ↦ m + k` custa a distância do flooding. -/
theorem bind_shift_approx {δ : ENNReal} (hS : S.Good δ) (m : D) (hm : S.okM m = true) {β : Type}
    (f h : D → PMF β) (hfh : ∀ k, f k = h (m + k)) :
    dist₁ (S.κ.bind f) (S.κ.bind h) ≤ δ := by
  have : S.κ.bind f = (S.κ.map (m + ·)).bind h := by
    rw [PMF.bind_map]; congr 1; funext k; exact hfh k
  rw [this]
  exact (dist₁_bind_left _ _ _).trans (hS.flood m hm)

macro "pq_simp" : tactic => `(tactic| simp_all [rstep, fmap, fF, fS, Fph, Fcontent, handle,
  route, simLeak, runF, verify, settleOut, keyOk, acceptKey, SSt.keyOut, send, RPhase.afterCt,
  RPhase.afterRcpt, PMF.pure_map, params, failOut, failOutR, AOut.inj, simOk, List.filter,
  settleIns, map_add, PDPr.step])

end DrmFormal.PQ.PDPrL
