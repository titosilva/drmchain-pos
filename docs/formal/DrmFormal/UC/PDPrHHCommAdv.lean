import DrmFormal.UC.PDPrHHInv

/-! Comutação para os comandos do adversário. -/

namespace DrmFormal.UC.PDPrHH

open DrmFormal.UC DrmFormal.UC.PDPr DrmFormal.ZModHH

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [DecidableEq G] {q : ℕ} [NeZero q]
variable {AssetId : Type} [DecidableEq AssetId]
variable (g : G) (catalog : AssetId → G) (corr : Corruption)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem comm_adv (hg : orderOf g = q) (s : RSt q G AssetId)
    (hs : Inv g catalog corr s) (a : AdvCmd q G AssetId) :
    (realStep g catalog corr s (.adv a)).map (Prod.map (fmap corr) id)
      = (ideal g catalog corr).step (fmap corr s) (.adv a) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  rcases a with _ | a | v | ⟨c, v⟩ | k | _ | k
  all_goals
    simp only [realStep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind, simAdv]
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
      | (pdpr_simp; done)
      | skip
  case deliver.false.true.false.bundleSent.false.some =>
    by_cases hx : s.sigC = s.sigP <;> pdpr_simp
  case deliver.false.true.false.bundleSent.true.some =>
    by_cases hx : s.sigC = s.sigP <;> pdpr_simp
  case deliver.true.false.false.ctSent.false.some =>
    by_cases hx : HH g s.c = s.sigP <;> pdpr_simp
  case deliver.true.false.true.ctSent.false.some =>
    by_cases hx : HH g s.c = s.sigP <;> pdpr_simp
  case deliver.true.false.false.bundleSent.false.some =>
    by_cases hx : HH g s.c = catalog a * HH g s.k
    · have hy := HH_sub_of g hg hx
      pdpr_simp
    · pdpr_simp
  case deliver.true.true.false.bundleSent.false.some =>
    by_cases hx : s.sigC = s.sigP <;> by_cases hy : s.sigP = catalog a * HH g s.k <;> pdpr_simp
  case mKey.false.false.true.mHas.false.some =>
    by_cases hx : HH g s.c = catalog a * HH g k
    · have haa : a' = a := Option.some.inj (ha'.symm.trans ha)
      subst haa
      have e : HH g s.k = HH g k := mul_left_cancel (k2.symm.trans hx)
      have := HH_injective g hg e
      subst this
      pdpr_simp
    · pdpr_simp
  case mKey.false.false.true.mHas.true.some =>
    by_cases hx : HH g s.c = catalog a * HH g k
    · have haa : a' = a := Option.some.inj (ha'.symm.trans ha)
      subst haa
      have e : HH g s.k = HH g k := mul_left_cancel (k2.symm.trans hx)
      have := HH_injective g hg e
      subst this
      pdpr_simp
    · pdpr_simp
  case mKey.true.false.true.mHas.false.some =>
    by_cases hx : HH g s.c = catalog a * HH g k
    · have hy := HH_sub_of g hg hx
      cases hcc : s.cContent
      · pdpr_simp
      · obtain ⟨a', ha', hm⟩ := h12 hph hcc
        have haa : a' = a := Option.some.inj (ha'.symm.trans ha)
        subst haa
        have e : s.m = s.c - k := HH_injective g hg (hm.trans hy.symm)
        pdpr_simp
    · pdpr_simp
  case mSettle.false.true.true.mHas.false.some =>
    by_cases hx : s.sigC = s.sigP <;> pdpr_simp
  case mSettle.false.true.true.mHas.true.some =>
    by_cases hx : s.sigC = s.sigP <;> pdpr_simp
  case mSettle.true.false.true.mHas.false.some =>
    by_cases hx : HH g s.c = catalog a * HH g s.k
    · have hy := HH_sub_of g hg hx
      cases hcc : s.cContent
      · pdpr_simp
      · obtain ⟨a', ha', hm⟩ := h12 hph hcc
        have haa : a' = a := Option.some.inj (ha'.symm.trans ha)
        subst haa
        have e : s.m = s.c - s.k := HH_injective g hg (hm.trans hy.symm)
        pdpr_simp
    · pdpr_simp
  case mSettle.true.true.true.mHas.false.some =>
    by_cases hx : s.sigC = s.sigP <;> by_cases hy : s.sigP = catalog a * HH g s.k <;> pdpr_simp


end DrmFormal.UC.PDPrHH
