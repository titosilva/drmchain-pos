import DrmFormal.UC.PDPrHHInv

/-! Preservação do invariante. -/

namespace DrmFormal.UC.PDPrHH

open DrmFormal.UC DrmFormal.UC.PDPr DrmFormal.ZModHH

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [DecidableEq G] {q : ℕ} [NeZero q]
variable {AssetId : Type} [DecidableEq AssetId]
variable (g : G) (catalog : AssetId → G) (corr : Corruption)

/-! ## Preservação do invariante -/

set_option maxHeartbeats 4000000 in
theorem pres (hg : orderOf g = q) (s : RSt q G AssetId)
    (hs : Inv g catalog corr s) (i : Input q G AssetId) :
    ∀ so ∈ (realStep g catalog corr s i).support, Inv g catalog corr so.1 := by
  intro so hso
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  rcases i with ⟨p, x⟩ | a
  · rcases p <;> rcases x with a | m <;> simp only [realStep] at hso
    case provider.provision =>
      rcases ha : s.aid with _ | a <;> simp only [ha] at hso
      · simp at hso; subst hso; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      · split_ifs at hso with c1 c2
        · simp only [PMF.support_map, Set.mem_image] at hso
          obtain ⟨k, -, rfl⟩ := hso
          simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt]
        · simp only [PMF.support_map, Set.mem_image] at hso
          obtain ⟨k, -, rfl⟩ := hso
          simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt]
        · simp at hso; subst hso; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    all_goals (simp only [PMF.support_pure, Set.mem_singleton_iff] at hso; subst hso)
    all_goals (try split_ifs) <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt]
  · rcases a with _ | a | v | ⟨c, v⟩ | k | _ | k <;> simp only [realStep] at hso
    all_goals (simp only [PMF.support_pure, Set.mem_singleton_iff] at hso; subst hso)
    all_goals
      cases hP : corr .provider <;> cases hC : corr .client <;> cases hM : corr .mediator <;>
        simp only [hP, hC, hM, Bool.true_eq_false, false_implies, true_implies, and_false,
          and_true, false_and, true_and, imp_false, not_true_eq_false] at h3 h4 h5 h6 h7 h8 h9 h10 h12 h13
    all_goals
      rcases hph : s.phase <;> cases hp : s.provPending <;> rcases ha : s.aid with _ | a <;>
      (try (have hx : s.provPending = true ∨ s.phase.afterCt = true := by
              simp [hph, hp, RPhase.afterCt]
            obtain ⟨a', ha', hm, hc, hsig⟩ := h4 hx
            obtain ⟨k1, k2, k3⟩ := ct_facts g catalog hg ha' hm hc hsig)) <;>
      (try (have hy : s.phase.afterRcpt = true := by simp [hph, RPhase.afterRcpt]
            obtain ⟨r1, r2⟩ := h5 hy)) <;>
      first
        | (simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]; done)
        | skip
    case deliver.false.true.false.bundleSent.false.some =>
      by_cases hx : s.sigC = s.sigP <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]
    case deliver.false.true.false.bundleSent.true.some =>
      by_cases hx : s.sigC = s.sigP <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]
    case deliver.true.false.false.ctSent.false.some =>
      by_cases hx : HH g s.c = s.sigP <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]
    case deliver.true.false.true.ctSent.false.some =>
      by_cases hx : HH g s.c = s.sigP <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]
    case deliver.true.false.false.bundleSent.false.some =>
      by_cases hx : HH g s.c = catalog a * HH g s.k <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]
    case deliver.true.true.false.bundleSent.false.some =>
      by_cases hx : s.sigC = s.sigP <;> by_cases hy : s.sigP = catalog a * HH g s.k <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]
    case mKey.false.false.true.mHas.false.some =>
      by_cases hx : HH g s.c = catalog a * HH g k <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]
    case mKey.false.false.true.mHas.true.some =>
      by_cases hx : HH g s.c = catalog a * HH g k <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]
    case mKey.true.false.true.mHas.false.some =>
      by_cases hx : HH g s.c = catalog a * HH g k
      · have hy := HH_sub_of g hg hx
        simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]
      · simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]
    case mSettle.false.true.true.mHas.false.some =>
      by_cases hx : s.sigC = s.sigP <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]
    case mSettle.false.true.true.mHas.true.some =>
      by_cases hx : s.sigC = s.sigP <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]
    case mSettle.true.false.true.mHas.false.some =>
      by_cases hx : HH g s.c = catalog a * HH g s.k <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]
    case mSettle.true.true.true.mHas.false.some =>
      by_cases hx : s.sigC = s.sigP <;> by_cases hy : s.sigP = catalog a * HH g s.k <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]


end DrmFormal.UC.PDPrHH
