import DrmFormal.PQ.PDPrLMap

/-! Preservação do invariante (híbrido, todo padrão de corrupção). -/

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

macro "pres_simp" : tactic => `(tactic| simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify,
  settleOut, failOutR, keyOk, acceptKey, map_add, settle])

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem pres_deliver {δ : ENNReal} (hS : S.Good δ) (s : RSt D R AssetId)
    (hs : Inv S catalog corr s) :
    ∀ so ∈ (rstep S catalog corr true s (.adv .deliver)).support, Inv S catalog corr so.1 := by
  intro so hso
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  simp only [rstep, PMF.support_pure, Set.mem_singleton_iff] at hso; subst hso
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
      | (pres_simp; done)
      | (by_cases hx : s.sigC = s.sigP <;> pres_simp; done)
      | skip
  case true.false.false.ctSent.false.some =>
    by_cases hx : S.H s.c = s.sigP <;> by_cases hy : S.okC s.c = true <;> pres_simp
  case true.false.true.ctSent.false.some =>
    by_cases hx : S.H s.c = s.sigP <;> by_cases hy : S.okC s.c = true <;> pres_simp
  case true.false.false.bundleSent.false.some =>
    by_cases hx : s.sigC = s.sigP <;> by_cases hy : s.sigP = catalog a' + S.H s.k <;>
      by_cases hz : S.okK s.k = true <;> by_cases hw : S.okM (s.c - s.k) = true <;>
      cases hcc : s.cContent <;>
      (try (have e : S.H s.c - S.H s.k = catalog a' := by rw [← r2, hy]; abel)) <;> pres_simp
  case true.true.false.bundleSent.false.some =>
    by_cases hx : s.sigC = s.sigP <;> by_cases hy : s.sigP = catalog a' + S.H s.k <;>
      by_cases hz : S.okK s.k = true <;> pres_simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem pres_cRequest {δ : ENNReal} (hS : S.Good δ) (s : RSt D R AssetId)
    (hs : Inv S catalog corr s) (a : AssetId) :
    ∀ so ∈ (rstep S catalog corr true s (.adv (.cRequest a))).support, Inv S catalog corr so.1 := by
  intro so hso
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  simp only [rstep, PMF.support_pure, Set.mem_singleton_iff] at hso; subst hso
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
      | (pres_simp; done)
      | (by_cases hx : s.sigC = s.sigP <;> pres_simp; done)
      | skip

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem pres_cReceipt {δ : ENNReal} (hS : S.Good δ) (s : RSt D R AssetId)
    (hs : Inv S catalog corr s) (v : R) :
    ∀ so ∈ (rstep S catalog corr true s (.adv (.cReceipt v))).support, Inv S catalog corr so.1 := by
  intro so hso
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  simp only [rstep, PMF.support_pure, Set.mem_singleton_iff] at hso; subst hso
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
      | (pres_simp; done)
      | (by_cases hx : s.sigC = s.sigP <;> pres_simp; done)
      | skip

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem pres_pSend {δ : ENNReal} (hS : S.Good δ) (s : RSt D R AssetId)
    (hs : Inv S catalog corr s) (c : D) (v : R) :
    ∀ so ∈ (rstep S catalog corr true s (.adv (.pSend c v))).support, Inv S catalog corr so.1 := by
  intro so hso
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  simp only [rstep, PMF.support_pure, Set.mem_singleton_iff] at hso; subst hso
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
      | (pres_simp; done)
      | (by_cases hx : s.sigC = s.sigP <;> pres_simp; done)
      | skip

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem pres_pBundle {δ : ENNReal} (hS : S.Good δ) (s : RSt D R AssetId)
    (hs : Inv S catalog corr s) (k : D) :
    ∀ so ∈ (rstep S catalog corr true s (.adv (.pBundle k))).support, Inv S catalog corr so.1 := by
  intro so hso
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  simp only [rstep, PMF.support_pure, Set.mem_singleton_iff] at hso; subst hso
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
      | (pres_simp; done)
      | (by_cases hx : s.sigC = s.sigP <;> pres_simp; done)
      | skip

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem pres_mSettle {δ : ENNReal} (hS : S.Good δ) (s : RSt D R AssetId)
    (hs : Inv S catalog corr s) :
    ∀ so ∈ (rstep S catalog corr true s (.adv .mSettle)).support, Inv S catalog corr so.1 := by
  intro so hso
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  simp only [rstep, PMF.support_pure, Set.mem_singleton_iff] at hso; subst hso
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
      | (pres_simp; done)
      | (by_cases hx : s.sigC = s.sigP <;> pres_simp; done)
      | skip
  case true.false.true.mHas.false.some =>
    by_cases hx : s.sigC = s.sigP <;> by_cases hy : s.sigP = catalog a' + S.H s.k <;>
      by_cases hz : S.okK s.k = true <;> by_cases hw : S.okM (s.c - s.k) = true <;>
      cases hcc : s.cContent <;>
      (try (have e : S.H s.c - S.H s.k = catalog a' := by rw [← r2, hy]; abel)) <;> pres_simp
  case true.true.true.mHas.false.some =>
    by_cases hx : s.sigC = s.sigP <;> by_cases hy : s.sigP = catalog a' + S.H s.k <;>
      by_cases hz : S.okK s.k = true <;> pres_simp

set_option maxHeartbeats 2000000 in
theorem pres_mKey {δ : ENNReal} (hS : S.Good δ) (s : RSt D R AssetId)
    (hs : Inv S catalog corr s) (k : D) :
    ∀ so ∈ (rstep S catalog corr true s (.adv (.mKey k))).support, Inv S catalog corr so.1 := by
  intro so hso
  simp only [rstep, PMF.support_pure, Set.mem_singleton_iff] at hso; subst hso
  rcases ha : s.aid with _ | a
  · exact hs
  · simp only
    by_cases hc : corr .mediator = true ∧ s.phase = .mHas ∧ corr .client = false ∧
        acceptKey S catalog corr true s a k
    · rw [if_pos hc]
      obtain ⟨hM, hph, hC, ⟨hk1, hk2⟩, hk3⟩ := hc
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
      by_cases hP : corr .provider = true
      · cases hcc : s.cContent
        · by_cases hm : S.okM (s.c - k) = true
          · have e : S.H (s.c - k) = catalog a := by rw [map_sub, hk1]; abel
            simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt]
          · simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt]
        · simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt]
      · have hP' : corr .provider = false := by simpa using hP
        simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt]
    · rw [if_neg hc]; exact hs

theorem pres_adv {δ : ENNReal} (hS : S.Good δ) (s : RSt D R AssetId)
    (hs : Inv S catalog corr s) (a : AdvCmd D R AssetId) :
    ∀ so ∈ (rstep S catalog corr true s (.adv a)).support, Inv S catalog corr so.1 := by
  rcases a with _ | a | v | ⟨c, v⟩ | k | _ | k
  · exact pres_deliver S catalog corr hS s hs
  · exact pres_cRequest S catalog corr hS s hs a
  · exact pres_cReceipt S catalog corr hS s hs v
  · exact pres_pSend S catalog corr hS s hs c v
  · exact pres_pBundle S catalog corr hS s hs k
  · exact pres_mSettle S catalog corr hS s hs
  · exact pres_mKey S catalog corr hS s hs k

set_option maxHeartbeats 4000000 in
theorem pres {δ : ENNReal} (hS : S.Good δ) (s : RSt D R AssetId)
    (hs : Inv S catalog corr s) (i : Input D R AssetId) :
    ∀ so ∈ (rstep S catalog corr true s i).support, Inv S catalog corr so.1 := by
  intro so hso
  rcases i with ⟨p, x⟩ | a
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
    rcases p <;> rcases x with a | m <;> simp only [rstep] at hso
    case provider.provision =>
      rcases ha : s.aid with _ | a <;> simp only [ha] at hso
      · simp at hso; subst hso; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      · split_ifs at hso with c1 c2
        · simp only [PMF.support_map, Set.mem_image] at hso
          obtain ⟨k, hk, rfl⟩ := hso
          have := hS.key_ok k hk
          simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt]
        · simp only [PMF.support_map, Set.mem_image] at hso
          obtain ⟨k, hk, rfl⟩ := hso
          have := hS.key_ok k hk
          simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt]
        · simp at hso; subst hso; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    all_goals (simp only [PMF.support_pure, Set.mem_singleton_iff] at hso; subst hso)
    all_goals (try split_ifs) <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt]
  · exact pres_adv S catalog corr hS s hs a so hso

end DrmFormal.PQ.PDPrL
