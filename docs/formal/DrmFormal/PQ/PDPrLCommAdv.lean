import DrmFormal.PQ.PDPrLMap

/-! Comutação exata para os comandos do adversário (híbrido, todo padrão de corrupção). -/

namespace DrmFormal.PQ.PDPrL

open DrmFormal.UC DrmFormal.UC.PDPr

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false

variable {D R : Type} [AddCommGroup D] [AddCommGroup R] [DecidableEq D] [DecidableEq R]
variable {AssetId : Type} [DecidableEq AssetId]
variable (S : Scheme D R) (catalog : AssetId → R) (corr : Corruption)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem comm_deliver {δ : ENNReal} (hS : S.Good δ)
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) :
    (rstep S catalog corr true s (.adv .deliver)).map (Prod.map (fmap corr) id)
      = (ideal S catalog corr).step (fmap corr s) (.adv .deliver) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  simp only [rstep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind, simAdv]
  cases hP : corr .provider <;> cases hC : corr .client <;> cases hM : corr .mediator <;>
    simp only [hP, hC, hM, Bool.true_eq_false, false_implies, true_implies, and_false,
      and_true, false_and, true_and, imp_false, not_true_eq_false] at h3 h4 h5 h6 h7 h8 h9 h10 h12 h13
  all_goals
    rcases hph : s.phase <;> cases hp : s.provPending <;> rcases ha : s.aid with _ | a' <;>
    (try (have hx : s.provPending = true ∨ s.phase.afterCt = true := by
            simp [hph, hp, RPhase.afterCt]
          obtain ⟨a'', ha', hmk, hm, hkk, hc, hsig⟩ := h4 hx
          obtain ⟨k1, k2, k3⟩ := ct_facts S catalog hm hc hsig
          have hcc : S.okC s.c = true := by rw [hc]; exact hS.ct_ok _ _ hmk hkk)) <;>
    (try (have hy : s.phase.afterRcpt = true := by simp [hph, RPhase.afterRcpt]
          obtain ⟨r1, r2, r3⟩ := h5 hy)) <;>
    first
      | (pq_simp; done)
      | (by_cases hx : s.sigC = s.sigP <;> pq_simp; done)
      | skip
  case true.false.false.ctSent.false.some =>
    by_cases hx : S.H s.c = s.sigP <;> by_cases hy : S.okC s.c = true <;> pq_simp
  case true.false.true.ctSent.false.some =>
    by_cases hx : S.H s.c = s.sigP <;> by_cases hy : S.okC s.c = true <;> pq_simp
  case true.false.false.bundleSent.false.some =>
    by_cases hx : s.sigC = s.sigP <;> by_cases hy : s.sigP = catalog a' + S.H s.k <;>
      by_cases hz : S.okK s.k = true <;> by_cases hw : S.okM (s.c - s.k) = true <;>
      cases hcc : s.cContent <;>
      (try (have e : S.H s.c - S.H s.k = catalog a' := by rw [← r2, hy]; abel)) <;> pq_simp
  case true.true.false.bundleSent.false.some =>
    by_cases hx : s.sigC = s.sigP <;> by_cases hy : s.sigP = catalog a' + S.H s.k <;>
      by_cases hz : S.okK s.k = true <;> pq_simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem comm_cRequest {δ : ENNReal} (hS : S.Good δ)
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) (a : AssetId) :
    (rstep S catalog corr true s (.adv (.cRequest a))).map (Prod.map (fmap corr) id)
      = (ideal S catalog corr).step (fmap corr s) (.adv (.cRequest a)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  simp only [rstep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind, simAdv]
  cases hP : corr .provider <;> cases hC : corr .client <;> cases hM : corr .mediator <;>
    simp only [hP, hC, hM, Bool.true_eq_false, false_implies, true_implies, and_false,
      and_true, false_and, true_and, imp_false, not_true_eq_false] at h3 h4 h5 h6 h7 h8 h9 h10 h12 h13
  all_goals
    rcases hph : s.phase <;> cases hp : s.provPending <;> rcases ha : s.aid with _ | a' <;>
    (try (have hx : s.provPending = true ∨ s.phase.afterCt = true := by
            simp [hph, hp, RPhase.afterCt]
          obtain ⟨a'', ha', hmk, hm, hkk, hc, hsig⟩ := h4 hx
          obtain ⟨k1, k2, k3⟩ := ct_facts S catalog hm hc hsig
          have hcc : S.okC s.c = true := by rw [hc]; exact hS.ct_ok _ _ hmk hkk)) <;>
    (try (have hy : s.phase.afterRcpt = true := by simp [hph, RPhase.afterRcpt]
          obtain ⟨r1, r2, r3⟩ := h5 hy)) <;>
    first
      | (pq_simp; done)
      | (by_cases hx : s.sigC = s.sigP <;> pq_simp; done)
      | skip

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem comm_cReceipt {δ : ENNReal} (hS : S.Good δ)
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) (v : R) :
    (rstep S catalog corr true s (.adv (.cReceipt v))).map (Prod.map (fmap corr) id)
      = (ideal S catalog corr).step (fmap corr s) (.adv (.cReceipt v)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  simp only [rstep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind, simAdv]
  cases hP : corr .provider <;> cases hC : corr .client <;> cases hM : corr .mediator <;>
    simp only [hP, hC, hM, Bool.true_eq_false, false_implies, true_implies, and_false,
      and_true, false_and, true_and, imp_false, not_true_eq_false] at h3 h4 h5 h6 h7 h8 h9 h10 h12 h13
  all_goals
    rcases hph : s.phase <;> cases hp : s.provPending <;> rcases ha : s.aid with _ | a' <;>
    (try (have hx : s.provPending = true ∨ s.phase.afterCt = true := by
            simp [hph, hp, RPhase.afterCt]
          obtain ⟨a'', ha', hmk, hm, hkk, hc, hsig⟩ := h4 hx
          obtain ⟨k1, k2, k3⟩ := ct_facts S catalog hm hc hsig
          have hcc : S.okC s.c = true := by rw [hc]; exact hS.ct_ok _ _ hmk hkk)) <;>
    (try (have hy : s.phase.afterRcpt = true := by simp [hph, RPhase.afterRcpt]
          obtain ⟨r1, r2, r3⟩ := h5 hy)) <;>
    first
      | (pq_simp; done)
      | (by_cases hx : s.sigC = s.sigP <;> pq_simp; done)
      | skip

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem comm_pSend {δ : ENNReal} (hS : S.Good δ)
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) (c : D) (v : R) :
    (rstep S catalog corr true s (.adv (.pSend c v))).map (Prod.map (fmap corr) id)
      = (ideal S catalog corr).step (fmap corr s) (.adv (.pSend c v)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  simp only [rstep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind, simAdv]
  cases hP : corr .provider <;> cases hC : corr .client <;> cases hM : corr .mediator <;>
    simp only [hP, hC, hM, Bool.true_eq_false, false_implies, true_implies, and_false,
      and_true, false_and, true_and, imp_false, not_true_eq_false] at h3 h4 h5 h6 h7 h8 h9 h10 h12 h13
  all_goals
    rcases hph : s.phase <;> cases hp : s.provPending <;> rcases ha : s.aid with _ | a' <;>
    (try (have hx : s.provPending = true ∨ s.phase.afterCt = true := by
            simp [hph, hp, RPhase.afterCt]
          obtain ⟨a'', ha', hmk, hm, hkk, hc, hsig⟩ := h4 hx
          obtain ⟨k1, k2, k3⟩ := ct_facts S catalog hm hc hsig
          have hcc : S.okC s.c = true := by rw [hc]; exact hS.ct_ok _ _ hmk hkk)) <;>
    (try (have hy : s.phase.afterRcpt = true := by simp [hph, RPhase.afterRcpt]
          obtain ⟨r1, r2, r3⟩ := h5 hy)) <;>
    first
      | (pq_simp; done)
      | (by_cases hx : s.sigC = s.sigP <;> pq_simp; done)
      | skip

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem comm_pBundle {δ : ENNReal} (hS : S.Good δ)
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) (k : D) :
    (rstep S catalog corr true s (.adv (.pBundle k))).map (Prod.map (fmap corr) id)
      = (ideal S catalog corr).step (fmap corr s) (.adv (.pBundle k)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  simp only [rstep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind, simAdv]
  cases hP : corr .provider <;> cases hC : corr .client <;> cases hM : corr .mediator <;>
    simp only [hP, hC, hM, Bool.true_eq_false, false_implies, true_implies, and_false,
      and_true, false_and, true_and, imp_false, not_true_eq_false] at h3 h4 h5 h6 h7 h8 h9 h10 h12 h13
  all_goals
    rcases hph : s.phase <;> cases hp : s.provPending <;> rcases ha : s.aid with _ | a' <;>
    (try (have hx : s.provPending = true ∨ s.phase.afterCt = true := by
            simp [hph, hp, RPhase.afterCt]
          obtain ⟨a'', ha', hmk, hm, hkk, hc, hsig⟩ := h4 hx
          obtain ⟨k1, k2, k3⟩ := ct_facts S catalog hm hc hsig
          have hcc : S.okC s.c = true := by rw [hc]; exact hS.ct_ok _ _ hmk hkk)) <;>
    (try (have hy : s.phase.afterRcpt = true := by simp [hph, RPhase.afterRcpt]
          obtain ⟨r1, r2, r3⟩ := h5 hy)) <;>
    first
      | (pq_simp; done)
      | (by_cases hx : s.sigC = s.sigP <;> pq_simp; done)
      | skip

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem comm_mSettle {δ : ENNReal} (hS : S.Good δ)
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) :
    (rstep S catalog corr true s (.adv .mSettle)).map (Prod.map (fmap corr) id)
      = (ideal S catalog corr).step (fmap corr s) (.adv .mSettle) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  simp only [rstep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind, simAdv]
  cases hP : corr .provider <;> cases hC : corr .client <;> cases hM : corr .mediator <;>
    simp only [hP, hC, hM, Bool.true_eq_false, false_implies, true_implies, and_false,
      and_true, false_and, true_and, imp_false, not_true_eq_false] at h3 h4 h5 h6 h7 h8 h9 h10 h12 h13
  all_goals
    rcases hph : s.phase <;> cases hp : s.provPending <;> rcases ha : s.aid with _ | a' <;>
    (try (have hx : s.provPending = true ∨ s.phase.afterCt = true := by
            simp [hph, hp, RPhase.afterCt]
          obtain ⟨a'', ha', hmk, hm, hkk, hc, hsig⟩ := h4 hx
          obtain ⟨k1, k2, k3⟩ := ct_facts S catalog hm hc hsig
          have hcc : S.okC s.c = true := by rw [hc]; exact hS.ct_ok _ _ hmk hkk)) <;>
    (try (have hy : s.phase.afterRcpt = true := by simp [hph, RPhase.afterRcpt]
          obtain ⟨r1, r2, r3⟩ := h5 hy)) <;>
    first
      | (pq_simp; done)
      | (by_cases hx : s.sigC = s.sigP <;> pq_simp; done)
      | skip
  case true.false.true.mHas.false.some =>
    by_cases hx : s.sigC = s.sigP <;> by_cases hy : s.sigP = catalog a' + S.H s.k <;>
      by_cases hz : S.okK s.k = true <;> by_cases hw : S.okM (s.c - s.k) = true <;>
      cases hcc : s.cContent <;>
      (try (have e : S.H s.c - S.H s.k = catalog a' := by rw [← r2, hy]; abel)) <;> pq_simp
  case true.true.true.mHas.false.some =>
    by_cases hx : s.sigC = s.sigP <;> by_cases hy : s.sigP = catalog a' + S.H s.k <;>
      by_cases hz : S.okK s.k = true <;> pq_simp

set_option maxHeartbeats 2000000 in
theorem comm_mKey {δ : ENNReal} (hS : S.Good δ)
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) (k : D) :
    (rstep S catalog corr true s (.adv (.mKey k))).map (Prod.map (fmap corr) id)
      = (ideal S catalog corr).step (fmap corr s) (.adv (.mKey k)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  simp only [rstep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind, simAdv]
  rcases ha : s.aid with _ | a
  · simp [fmap, fS, ha, runF, handle, PMF.pure_map]
  · by_cases hc : corr .mediator = true ∧ s.phase = .mHas ∧ corr .client = false
    · obtain ⟨hM, hph, hC⟩ := hc
      have hy : s.phase.afterRcpt = true := by simp [hph, RPhase.afterRcpt]
      obtain ⟨r1, r2, r3⟩ := h5 hC hy
      by_cases hP : corr .provider = true
      · by_cases hk : S.H s.c = catalog a + S.H k ∧ S.okK k = true
        · obtain ⟨hk1, hk2⟩ := hk
          have hsk : s.sigP = catalog a + S.H k := r2.trans hk1
          have e : S.H s.c - S.H k = catalog a := by rw [hk1]; abel
          cases hcc : s.cContent
          · by_cases hm : S.okM (s.c - k) = true
            · simp [fmap, fS, fF, Fph, Fcontent, ha, hph, hM, hC, hP, acceptKey, keyOk, hk1, hk2, hsk,
                hcc, hm, e, runF, handle, route, simLeak, PDPr.step, send, simOk, PMF.pure_map,
                AOut.inj, List.filter, params]
            · simp [fmap, fS, fF, Fph, Fcontent, ha, hph, hM, hC, hP, acceptKey, keyOk, hk1, hk2, hsk,
                hcc, hm, e, runF, handle, route, simLeak, PDPr.step, send, simOk, PMF.pure_map,
                AOut.inj, List.filter, params, failOut, failOutR]
          · obtain ⟨a', ha', hm1, hm2⟩ := h12 hP hC hph hcc
            rw [ha] at ha'; cases ha'
            simp [fmap, fS, fF, Fph, Fcontent, ha, hph, hM, hC, hP, acceptKey, keyOk, hk1, hk2, hsk,
              hcc, e, runF, handle, route, simLeak, PDPr.step, send, simOk, PMF.pure_map,
              AOut.inj, List.filter, params]
        · have hk' : ¬ (s.sigP = catalog a + S.H k ∧ S.okK k = true) := by rwa [r2]
          simp [fmap, fS, ha, hph, hM, hC, hP, acceptKey, keyOk, hk, hk', runF, handle, PMF.pure_map]
      · have hP' : corr .provider = false := by simpa using hP
        have hx : s.provPending = true ∨ s.phase.afterCt = true := by simp [hph, RPhase.afterCt]
        obtain ⟨a', ha', hmk, hm, hkk, hcv, hsig⟩ := h4 hP' hx
        rw [ha] at ha'; cases ha'
        obtain ⟨k1, k2, k3⟩ := ct_facts S catalog hm hcv hsig
        by_cases hk : k = s.k
        · subst hk
          simp [fmap, fS, fF, Fph, Fcontent, ha, hph, hM, hC, hP', acceptKey, keyOk, k1, k2, k3, hkk,
            runF, handle, route, simLeak, PDPr.step, send, simOk, PMF.pure_map, AOut.inj, List.filter]
        · simp [fmap, fS, ha, hph, hM, hC, hP', acceptKey, hk, runF, handle, PMF.pure_map]
    · simp only [not_and_or] at hc
      rcases hc with hM | hph | hC
      · simp at hM; simp [fmap, fS, ha, hM, runF, handle, PMF.pure_map]
      · simp [fmap, fS, ha, hph, runF, handle, PMF.pure_map]
      · simp at hC; simp [fmap, fS, ha, hC, runF, handle, PMF.pure_map]

theorem comm_adv {δ : ENNReal} (hS : S.Good δ)
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) (a : AdvCmd D R AssetId) :
    (rstep S catalog corr true s (.adv a)).map (Prod.map (fmap corr) id)
      = (ideal S catalog corr).step (fmap corr s) (.adv a) := by
  rcases a with _ | a | v | ⟨c, v⟩ | k | _ | k
  · exact comm_deliver S catalog corr hS s hs
  · exact comm_cRequest S catalog corr hS s hs a
  · exact comm_cReceipt S catalog corr hS s hs v
  · exact comm_pSend S catalog corr hS s hs c v
  · exact comm_pBundle S catalog corr hS s hs k
  · exact comm_mSettle S catalog corr hS s hs
  · exact comm_mKey S catalog corr hS s hs k

end DrmFormal.PQ.PDPrL
