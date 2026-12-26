import DrmFormal.PQ.PDPrLMap

/-! Comutação para entradas das partes (híbrido, provedor honesto).

A única entrada com erro é a provisão honesta com cliente corrompido: o real entrega
`c = m + k` e o simulador sorteia `c ← κ`; a distância é o *flooding* `δ`. -/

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

theorem dist_le_of_eq {α : Type} {δ : ENNReal} {p q : PMF α} (h : p = q) : dist₁ p q ≤ δ := by
  rw [h, dist₁_self]; exact bot_le

set_option maxHeartbeats 1000000 in
theorem comm_provision {δ : ENNReal} (hS : S.Good δ) (hP : corr .provider = false)
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) (m : D) :
    dist₁ ((rstep S catalog corr true s (.party .provider (.provision m))).map (Prod.map (fmap corr) id))
      ((ideal S catalog corr).step (fmap corr s) (.party .provider (.provision m))) ≤ δ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  simp only [rstep, ideal, idealWorld, Fpdpr, sim, toF, hP, Bool.false_eq_true, ite_false]
  rcases ha : s.aid with _ | a
  · refine dist_le_of_eq ?_
    rcases hph : s.phase <;> cases hp : s.provPending <;> simp_all [fmap, fF, Fph, PDPr.step, handle, PMF.pure_map]
  · by_cases hm : S.okM m = true ∧ S.H m = catalog a
    · obtain ⟨hm1, hm2⟩ := hm
      cases hC : corr .client
      all_goals
        rcases hph : s.phase <;> cases hp : s.provPending
        all_goals first
          | (refine dist_le_of_eq ?_
             simp_all [fmap, fF, fS, Fph, Fcontent, PDPr.step, params, handle, PMF.pure_map]; done)
          | skip
        all_goals
          simp only [fmap, fF, fS, Fph, Fcontent, PDPr.step, params, handle, hph, hp, hm1, hm2,
            ha, if_true, true_and, and_self, route, simLeak, hP, hC, Bool.false_eq_true, ite_false,
            ite_true, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      all_goals simp only [reduceCtorEq, ite_true, ite_false, PMF.bind_bind, PMF.pure_bind,
        false_and, and_false, if_false, false_or, or_false, true_and]
      all_goals first
        | (refine dist_le_of_eq (congrArg (PMF.bind _) (funext fun k => ?_))
           simp [Prod.map, fmap, fF, fS, Fph, Fcontent, hC, hP, hm2, map_add, AOut.inj]; done)
        | (refine bind_shift_approx S hS m hm1 _ _ (fun k => ?_)
           simp [Prod.map, fmap, fF, fS, Fph, Fcontent, hC, hP, AOut.inj])
    · refine dist_le_of_eq ?_
      have hm' : ¬ (S.okM m = true ∧ S.H m = catalog a) := hm
      rcases hph : s.phase <;> cases hp : s.provPending <;>
        simp [fmap, fF, Fph, Fcontent, PDPr.step, params, handle, PMF.pure_map, hph, hp, ha, hm', runF, hP]

set_option maxHeartbeats 4000000 in
theorem comm_provision_corrupt (hP : corr .provider = true)
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) (m : D) :
    (rstep S catalog corr true s (.party .provider (.provision m))).map (Prod.map (fmap corr) id)
      = (ideal S catalog corr).step (fmap corr s) (.party .provider (.provision m)) := by
  simp only [rstep, ideal, idealWorld, Fpdpr, sim, toF, hP, PMF.pure_map, PMF.pure_bind]
  rcases ha : s.aid with _ | a <;> simp [hP, ha, simOk, handle, runF, List.filter, PMF.pure_map]

set_option maxHeartbeats 4000000 in
theorem comm_party_eq
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) (p : Party) (x : PIn D AssetId)
    (hx : ¬ (p = .provider ∧ ∃ m, x = .provision m)) :
    (rstep S catalog corr true s (.party p x)).map (Prod.map (fmap corr) id)
      = (ideal S catalog corr).step (fmap corr s) (.party p x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  rcases p <;> rcases x with a | m
  all_goals try (exact absurd ⟨rfl, _, rfl⟩ hx)
  all_goals
    simp only [rstep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind]
  all_goals
    cases hP : corr .provider <;> cases hC : corr .client <;> cases hM : corr .mediator <;>
      simp only [hP, hC, hM, Bool.true_eq_false, false_implies, true_implies, and_false,
        and_true, false_and, true_and, imp_false, not_true_eq_false] at h3 h4 h5 h6 h7 h8 h9 h10 h12 h13
  all_goals
    rcases hph : s.phase <;> cases hp : s.provPending <;> rcases ha : s.aid with _ | a' <;>
    first
      | (pq_simp; done)
      | (cases hcc : s.cContent <;> pq_simp; done)

theorem comm_party {δ : ENNReal} (hS : S.Good δ)
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) (p : Party) (x : PIn D AssetId) :
    dist₁ ((rstep S catalog corr true s (.party p x)).map (Prod.map (fmap corr) id))
      ((ideal S catalog corr).step (fmap corr s) (.party p x)) ≤ δ := by
  by_cases hx : p = .provider ∧ ∃ m, x = .provision m
  · obtain ⟨rfl, m, rfl⟩ := hx
    cases hP : corr .provider
    · exact comm_provision S catalog corr hS hP s hs m
    · exact dist_le_of_eq (comm_provision_corrupt S catalog corr hP s hs m)
  · exact dist_le_of_eq (comm_party_eq S catalog corr s hs p x hx)

end DrmFormal.PQ.PDPrL
