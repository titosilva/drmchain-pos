import DrmFormal.PQ.PDPrLMap

/-! Comutação exata para os comandos do adversário (híbrido, provedor honesto). -/

namespace DrmFormal.PQ.PDPrL

open DrmFormal.UC DrmFormal.UC.PDPr

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {D R : Type} [AddCommGroup D] [AddCommGroup R] [DecidableEq D] [DecidableEq R]
variable {AssetId : Type} [DecidableEq AssetId]
variable (S : Scheme D R) (catalog : AssetId → R) (corr : Corruption)




set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem comm_deliver {δ : ENNReal} (hS : S.Good δ) (hP : corr .provider = false)
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) :
    (rstep S catalog corr true s (.adv .deliver)).map (Prod.map (fmap corr) id)
      = (ideal S catalog corr).step (fmap corr s) (.adv .deliver) := by
  obtain ⟨h1, h2, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hs
  simp only [rstep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind, simAdv]
  cases hC : corr .client <;> cases hM : corr .mediator <;>
    simp only [hP, hC, hM, Bool.true_eq_false, false_implies, true_implies, and_false,
      and_true, false_and, true_and, imp_false, not_true_eq_false] at h5 h6 h8 h10
  all_goals
    rcases hph : s.phase <;> cases hp : s.provPending <;> rcases ha : s.aid with _ | a' <;>
    (try (have hx : s.provPending = true ∨ s.phase.afterCt = true := by
            simp [hph, hp, RPhase.afterCt]
          obtain ⟨a'', ha', hmk, hm, hkk, hc, hsig⟩ := h4 hx
          obtain ⟨k1, k2, k3⟩ := ct_facts S catalog hm hc hsig
          have hcc : S.okC s.c = true := by rw [hc]; exact hS.ct_ok _ _ hmk hkk)) <;>
    (try (have hy : s.phase.afterRcpt = true := by simp [hph, RPhase.afterRcpt]
          obtain ⟨r1, r2⟩ := h5 hy)) <;>
    first
      | (pq_simp; done)
      | skip
  all_goals (by_cases hx : s.sigC = s.sigP <;> pq_simp)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem comm_cRequest {δ : ENNReal} (hS : S.Good δ) (hP : corr .provider = false)
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) (a : AssetId) :
    (rstep S catalog corr true s (.adv (.cRequest a))).map (Prod.map (fmap corr) id)
      = (ideal S catalog corr).step (fmap corr s) (.adv (.cRequest a)) := by
  obtain ⟨h1, h2, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hs
  simp only [rstep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind, simAdv]
  cases hC : corr .client <;> cases hM : corr .mediator <;>
    simp only [hP, hC, hM, Bool.true_eq_false, false_implies, true_implies, and_false,
      and_true, false_and, true_and, imp_false, not_true_eq_false] at h5 h6 h8 h10
  all_goals
    rcases hph : s.phase <;> cases hp : s.provPending <;> rcases ha : s.aid with _ | a' <;>
    (try (have hx : s.provPending = true ∨ s.phase.afterCt = true := by
            simp [hph, hp, RPhase.afterCt]
          obtain ⟨a'', ha', hmk, hm, hkk, hc, hsig⟩ := h4 hx
          obtain ⟨k1, k2, k3⟩ := ct_facts S catalog hm hc hsig
          have hcc : S.okC s.c = true := by rw [hc]; exact hS.ct_ok _ _ hmk hkk)) <;>
    (try (have hy : s.phase.afterRcpt = true := by simp [hph, RPhase.afterRcpt]
          obtain ⟨r1, r2⟩ := h5 hy)) <;>
    pq_simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem comm_cReceipt {δ : ENNReal} (hS : S.Good δ) (hP : corr .provider = false)
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) (v : R) :
    (rstep S catalog corr true s (.adv (.cReceipt v))).map (Prod.map (fmap corr) id)
      = (ideal S catalog corr).step (fmap corr s) (.adv (.cReceipt v)) := by
  obtain ⟨h1, h2, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hs
  simp only [rstep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind, simAdv]
  cases hC : corr .client <;> cases hM : corr .mediator <;>
    simp only [hP, hC, hM, Bool.true_eq_false, false_implies, true_implies, and_false,
      and_true, false_and, true_and, imp_false, not_true_eq_false] at h5 h6 h8 h10
  all_goals
    rcases hph : s.phase <;> cases hp : s.provPending <;> rcases ha : s.aid with _ | a' <;>
    (try (have hx : s.provPending = true ∨ s.phase.afterCt = true := by
            simp [hph, hp, RPhase.afterCt]
          obtain ⟨a'', ha', hmk, hm, hkk, hc, hsig⟩ := h4 hx
          obtain ⟨k1, k2, k3⟩ := ct_facts S catalog hm hc hsig
          have hcc : S.okC s.c = true := by rw [hc]; exact hS.ct_ok _ _ hmk hkk)) <;>
    (try (have hy : s.phase.afterRcpt = true := by simp [hph, RPhase.afterRcpt]
          obtain ⟨r1, r2⟩ := h5 hy)) <;>
    pq_simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem comm_pSend {δ : ENNReal} (hS : S.Good δ) (hP : corr .provider = false)
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) (c : D) (v : R) :
    (rstep S catalog corr true s (.adv (.pSend c v))).map (Prod.map (fmap corr) id)
      = (ideal S catalog corr).step (fmap corr s) (.adv (.pSend c v)) := by
  obtain ⟨h1, h2, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hs
  simp only [rstep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind, simAdv]
  cases hC : corr .client <;> cases hM : corr .mediator <;>
    simp only [hP, hC, hM, Bool.true_eq_false, false_implies, true_implies, and_false,
      and_true, false_and, true_and, imp_false, not_true_eq_false] at h5 h6 h8 h10
  all_goals
    rcases hph : s.phase <;> cases hp : s.provPending <;> rcases ha : s.aid with _ | a' <;>
    (try (have hx : s.provPending = true ∨ s.phase.afterCt = true := by
            simp [hph, hp, RPhase.afterCt]
          obtain ⟨a'', ha', hmk, hm, hkk, hc, hsig⟩ := h4 hx
          obtain ⟨k1, k2, k3⟩ := ct_facts S catalog hm hc hsig
          have hcc : S.okC s.c = true := by rw [hc]; exact hS.ct_ok _ _ hmk hkk)) <;>
    (try (have hy : s.phase.afterRcpt = true := by simp [hph, RPhase.afterRcpt]
          obtain ⟨r1, r2⟩ := h5 hy)) <;>
    pq_simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem comm_pBundle {δ : ENNReal} (hS : S.Good δ) (hP : corr .provider = false)
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) (k : D) :
    (rstep S catalog corr true s (.adv (.pBundle k))).map (Prod.map (fmap corr) id)
      = (ideal S catalog corr).step (fmap corr s) (.adv (.pBundle k)) := by
  obtain ⟨h1, h2, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hs
  simp only [rstep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind, simAdv]
  cases hC : corr .client <;> cases hM : corr .mediator <;>
    simp only [hP, hC, hM, Bool.true_eq_false, false_implies, true_implies, and_false,
      and_true, false_and, true_and, imp_false, not_true_eq_false] at h5 h6 h8 h10
  all_goals
    rcases hph : s.phase <;> cases hp : s.provPending <;> rcases ha : s.aid with _ | a' <;>
    (try (have hx : s.provPending = true ∨ s.phase.afterCt = true := by
            simp [hph, hp, RPhase.afterCt]
          obtain ⟨a'', ha', hmk, hm, hkk, hc, hsig⟩ := h4 hx
          obtain ⟨k1, k2, k3⟩ := ct_facts S catalog hm hc hsig
          have hcc : S.okC s.c = true := by rw [hc]; exact hS.ct_ok _ _ hmk hkk)) <;>
    (try (have hy : s.phase.afterRcpt = true := by simp [hph, RPhase.afterRcpt]
          obtain ⟨r1, r2⟩ := h5 hy)) <;>
    pq_simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem comm_mSettle {δ : ENNReal} (hS : S.Good δ) (hP : corr .provider = false)
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) :
    (rstep S catalog corr true s (.adv .mSettle)).map (Prod.map (fmap corr) id)
      = (ideal S catalog corr).step (fmap corr s) (.adv .mSettle) := by
  obtain ⟨h1, h2, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hs
  simp only [rstep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind, simAdv]
  cases hC : corr .client <;> cases hM : corr .mediator <;>
    simp only [hP, hC, hM, Bool.true_eq_false, false_implies, true_implies, and_false,
      and_true, false_and, true_and, imp_false, not_true_eq_false] at h5 h6 h8 h10
  all_goals
    rcases hph : s.phase <;> cases hp : s.provPending <;> rcases ha : s.aid with _ | a' <;>
    (try (have hx : s.provPending = true ∨ s.phase.afterCt = true := by
            simp [hph, hp, RPhase.afterCt]
          obtain ⟨a'', ha', hmk, hm, hkk, hc, hsig⟩ := h4 hx
          obtain ⟨k1, k2, k3⟩ := ct_facts S catalog hm hc hsig
          have hcc : S.okC s.c = true := by rw [hc]; exact hS.ct_ok _ _ hmk hkk)) <;>
    (try (have hy : s.phase.afterRcpt = true := by simp [hph, RPhase.afterRcpt]
          obtain ⟨r1, r2⟩ := h5 hy)) <;>
    first
      | (pq_simp; done)
      | skip
  all_goals (by_cases hx : s.sigC = s.sigP <;> pq_simp)

set_option maxHeartbeats 1000000 in
theorem comm_mKey {δ : ENNReal} (hS : S.Good δ) (hP : corr .provider = false)
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) (k : D) :
    (rstep S catalog corr true s (.adv (.mKey k))).map (Prod.map (fmap corr) id)
      = (ideal S catalog corr).step (fmap corr s) (.adv (.mKey k)) := by
  obtain ⟨h1, h2, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hs
  simp only [rstep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind, simAdv]
  rcases ha : s.aid with _ | a
  · simp [fmap, fS, ha, runF, handle, PMF.pure_map]
  · have hfa : (fmap corr s).2.aid = some a := by simp [fmap, fS, ha]
    by_cases hc : corr .mediator = true ∧ s.phase = .mHas ∧ corr .client = false
    · obtain ⟨hM, hph, hC⟩ := hc
      have hx : s.provPending = true ∨ s.phase.afterCt = true := by simp [hph, RPhase.afterCt]
      obtain ⟨a', ha', hmk, hm, hkk, hcv, hsig⟩ := h4 hx
      rw [ha] at ha'; cases ha'
      obtain ⟨k1, k2, k3⟩ := ct_facts S catalog hm hcv hsig
      by_cases hk : k = s.k
      · subst hk
        simp [fmap, fS, fF, Fph, Fcontent, ha, hph, hM, hC, hP, acceptKey, keyOk, k1, k2, k3, hkk,
          runF, handle, route, simLeak, PDPr.step, send, simOk, PMF.pure_map, AOut.inj, List.filter]
      · simp [fmap, fS, ha, hph, hM, hC, hP, acceptKey, hk, runF, handle, PMF.pure_map]
    · simp only [not_and_or] at hc
      rcases hc with hM | hph | hC
      · simp at hM; simp [fmap, fS, ha, hM, runF, handle, PMF.pure_map]
      · simp [fmap, fS, ha, hph, runF, handle, PMF.pure_map]
      · simp at hC; simp [fmap, fS, ha, hC, runF, handle, PMF.pure_map]

theorem comm_adv {δ : ENNReal} (hS : S.Good δ) (hP : corr .provider = false)
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) (a : AdvCmd D R AssetId) :
    (rstep S catalog corr true s (.adv a)).map (Prod.map (fmap corr) id)
      = (ideal S catalog corr).step (fmap corr s) (.adv a) := by
  rcases a with _ | a | v | ⟨c, v⟩ | k | _ | k
  · exact comm_deliver S catalog corr hS hP s hs
  · exact comm_cRequest S catalog corr hS hP s hs a
  · exact comm_cReceipt S catalog corr hS hP s hs v
  · exact comm_pSend S catalog corr hS hP s hs c v
  · exact comm_pBundle S catalog corr hS hP s hs k
  · exact comm_mSettle S catalog corr hS hP s hs
  · exact comm_mKey S catalog corr hS hP s hs k

end DrmFormal.PQ.PDPrL
