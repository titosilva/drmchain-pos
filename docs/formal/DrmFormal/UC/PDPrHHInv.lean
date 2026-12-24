import DrmFormal.UC.PDPrHHMap

/-!
# π_HH emula F_PDPr: invariante e lemas auxiliares

A prova é por mapa de estados (`StateMap`) e é genérica no padrão de corrupção
estática `corr`: vale para todos os 8 padrões, inclusive as coalizões.

Onde cada ingrediente entra:

* **homomorfismo** (`HH_add`): com provedor honesto, o simulador calcula
  `σ_P = HH_aid · HH(k)` sem conhecer `m`, e isso é igual a `HH(m + k)`;
* **one-time pad perfeito** (`otp_perfect`): com cliente corrompido, o adversário
  vê `c = m + k`; o simulador sorteia `c` uniforme, e as distribuições coincidem;
* **verificação pelo cliente honesto**: o mediador corrompido só consegue entregar
  conteúdo com a chave certa (injetividade de `HH`), e o provedor corrompido só
  leva o cliente honesto a assinar `HH(c)` igual a `σ_P`;
* **ledger publicamente verificável**: o mediador corrompido não publica liquidação
  inválida;
* **coalizão cliente + mediador**: o simulador obtém `m` de `F` (`contentOnly`) e
  revela `k = c − m`;
* **provedor e cliente corrompidos**: não há conteúdo a garantir (`forceSettle`).
-/

namespace DrmFormal.UC.PDPrHH

open DrmFormal.UC DrmFormal.UC.PDPr DrmFormal.ZModHH

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [DecidableEq G] {q : ℕ} [NeZero q]
variable {AssetId : Type} [DecidableEq AssetId]
variable (g : G) (catalog : AssetId → G) (corr : Corruption)

/-- Invariante do mundo real (estados alcançáveis). -/
def Inv (s : RSt q G AssetId) : Prop :=
  (s.phase = .idle → s.provPending = false) ∧
  (s.phase ≠ .idle → s.aid ≠ none) ∧
  (corr .provider = true → s.provPending = false) ∧
  (corr .provider = false → s.provPending = true ∨ s.phase.afterCt = true →
      ∃ a, s.aid = some a ∧ HH g s.m = catalog a ∧ s.c = s.m + s.k ∧ s.sigP = HH g s.c) ∧
  (corr .client = false → s.phase.afterRcpt = true → s.sigC = HH g s.c ∧ s.sigP = HH g s.c) ∧
  (s.phase = .ctRecv → corr .client = true) ∧
  (s.phase = .rcptRecv → corr .provider = true) ∧
  (s.phase = .mHas → corr .mediator = true) ∧
  (s.phase = .refused → corr .provider = true) ∧
  (s.phase = .failed → corr .provider = true ∨ corr .client = true) ∧
  (s.phase = .reqRecv → s.provPending = false) ∧
  (corr .provider = true → corr .client = false → s.phase = .mHas → s.cContent = true →
      ∃ a, s.aid = some a ∧ HH g s.m = catalog a) ∧
  (corr .provider = true → corr .client = false → s.cContent = true →
      s.phase = .mHas ∨ s.phase = .settled)

theorem ct_facts (hg : orderOf g = q) {s : RSt q G AssetId} {a : AssetId}
    (ha : s.aid = some a) (hm : HH g s.m = catalog a) (hc : s.c = s.m + s.k)
    (hsig : s.sigP = HH g s.c) :
    s.sigP = catalog a * HH g s.k ∧ HH g s.c = catalog a * HH g s.k ∧ s.c - s.k = s.m := by
  have e : HH g s.c = catalog a * HH g s.k := by rw [hc, HH_add g hg, hm]
  exact ⟨hsig.trans e, e, by rw [hc]; ring⟩

/-- `HH(c − k) = HH_aid` sempre que `HH(c) = HH_aid · HH(k)`. -/
theorem HH_sub_of (hg : orderOf g = q) {c k : ZMod q} {t : G} (h : HH g c = t * HH g k) :
    HH g (c - k) = t := by
  have : HH g c = HH g (c - k) * HH g k := by rw [← HH_add g hg]; ring_nf
  rw [this] at h
  exact mul_right_cancel h

/-- Troca de variável pelo one-time pad: `k ↦ m + k` preserva a uniforme. -/
theorem bind_shift (hg : orderOf g = q) (m : ZMod q) {β : Type} (f h : ZMod q → PMF β)
    (hfh : ∀ k, f k = h (m + k)) : (unif (ZMod q)).bind f = (unif (ZMod q)).bind h := by
  have : f = h ∘ (fun k => m + k) := funext hfh
  rw [this, ← PMF.bind_map, otp_perfect m]

theorem HH_sub_iff (hg : orderOf g = q) (c k : ZMod q) (t : G) :
    HH g (c - k) = t ↔ HH g c = t * HH g k := by
  constructor
  · intro h; rw [← h, ← HH_add g hg]; ring_nf
  · exact HH_sub_of g hg

macro "pdpr_simp"  : tactic => `(tactic| simp_all [step, fmap, fF, fS, Fph, Fcontent, handle,
  route, simLeak, runF, verify, settleOut, SSt.keyOut, send, RPhase.afterCt, RPhase.afterRcpt,
  PMF.pure_map, params, failOut, failOutR, AOut.inj, simOk, List.filter, settleIns])

end DrmFormal.UC.PDPrHH
