import DrmFormal.UC.PDPrHHInv

/-! Comutação para as entradas das partes (inclui o one-time pad). -/

namespace DrmFormal.UC.PDPrHH

open DrmFormal.UC DrmFormal.UC.PDPr DrmFormal.ZModHH

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [DecidableEq G] {q : ℕ} [NeZero q]
variable {AssetId : Type} [DecidableEq AssetId]
variable (g : G) (catalog : AssetId → G) (corr : Corruption)

set_option maxHeartbeats 4000000 in
theorem comm_party (hg : orderOf g = q) (s : RSt q G AssetId)
    (hs : Inv g catalog corr s) (p : Party) (x : PIn q AssetId) :
    (realStep g catalog corr s (.party p x)).map (Prod.map (fmap corr) id)
      = (ideal g catalog corr).step (fmap corr s) (.party p x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  rcases p <;> rcases x with a | m
  all_goals
    simp only [realStep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind]
  all_goals
    cases hP : corr .provider <;> cases hC : corr .client <;> cases hM : corr .mediator <;>
      simp only [hP, hC, hM, Bool.true_eq_false, false_implies, true_implies, and_false,
        and_true, false_and, true_and, imp_false, not_true_eq_false] at h3 h4 h5 h6 h7 h8 h9 h10 h12 h13
  all_goals
    rcases hph : s.phase <;> cases hp : s.provPending <;> rcases ha : s.aid with _ | a <;>
    first
      | (pdpr_simp; done)
      | skip
  case client.request.true.false.true.mHas.false.some =>
    cases hcc : s.cContent <;> pdpr_simp
  all_goals
    by_cases hm : HH g m = catalog a
    all_goals first
      | (pdpr_simp; done)
      | skip
  all_goals
    simp only [step, fmap, fF, fS, Fph, Fcontent, handle, route, simLeak, params, AOut.inj, hph, hp, hP,
      hC, hM, ha, hm, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, reduceCtorEq,
      ↓reduceIte, Bool.false_eq_true, and_self, and_true, true_and, if_true, if_false,
      List.append_nil, List.nil_append, Prod.map, id]
  all_goals first
    | (refine congrArg (PMF.bind _) (funext fun k => ?_); simp [HH_add g hg, hm, AOut.inj]; done)
    | (refine bind_shift g hg m _ _ (fun k => ?_); simp [AOut.inj]; done)


end DrmFormal.UC.PDPrHH
