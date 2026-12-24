import DrmFormal.UC.PDPrHHMap

/-!
# π_HH emula F_PDPr: caso sem corrupção

Prova por mapa de estados (`StateMap`): para todo estado real alcançável (`InvH`),
o passo real seguido de `fmap` tem a mesma distribuição que o passo ideal a partir
de `fmap s`. O único passo aleatório é o sorteio de `k` na provisão, e ali o
simulador sorteia o mesmo `k` e calcula `σ_P = HH_aid · HH(k)`, que é igual a
`HH(m + k)` pelo homomorfismo (`HH_add`).
-/
namespace DrmFormal.UC.PDPrHH
open DrmFormal.UC DrmFormal.UC.PDPr DrmFormal.ZModHH
variable {G : Type} [Group G] [DecidableEq G] {q : ℕ} [NeZero q]
variable {AssetId : Type} [DecidableEq AssetId]
variable (g : G) (catalog : AssetId → G)

def corr0 : Corruption := fun _ => false

def InvH (s : RSt q G AssetId) : Prop :=
  (s.phase = .idle → s.provPending = false) ∧
  (s.phase ≠ .idle → s.aid ≠ none) ∧
  (s.provPending = true ∨ s.phase.afterCt = true →
      ∃ a, s.aid = some a ∧ HH g s.m = catalog a ∧ s.c = s.m + s.k ∧ s.sigP = HH g s.c) ∧
  (s.phase.afterRcpt = true → s.sigC = HH g s.c) ∧
  s.phase ≠ .ctRecv ∧ s.phase ≠ .rcptRecv ∧ s.phase ≠ .mHas ∧ s.phase ≠ .refused ∧
  s.phase ≠ .failed

theorem ct_facts (hg : orderOf g = q) {s : RSt q G AssetId} {a : AssetId}
    (ha : s.aid = some a) (hm : HH g s.m = catalog a) (hc : s.c = s.m + s.k)
    (hsig : s.sigP = HH g s.c) :
    s.sigP = catalog a * HH g s.k ∧ HH g s.c = catalog a * HH g s.k ∧ s.c - s.k = s.m := by
  have e : HH g s.c = catalog a * HH g s.k := by rw [hc, HH_add g hg, hm]
  exact ⟨hsig.trans e, e, by rw [hc]; ring⟩

macro "pdpr_simp" : tactic => `(tactic| simp_all [corr0, step, fmap, fF, fS, Fph, Fcontent, handle,
  route, simLeak, runF, verify, settleOut, SSt.keyOut, send, RPhase.afterCt, RPhase.afterRcpt,
  PMF.pure_map, params])

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000 in
theorem comm0_adv (hg : orderOf g = q) (s : RSt q G AssetId) (hs : InvH g catalog s)
    (a : AdvCmd q G AssetId) :
    (realStep g catalog corr0 s (.adv a)).map (Prod.map (fmap corr0) id)
      = (ideal g catalog corr0).step (fmap corr0 s) (.adv a) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hs
  rcases a with _ | a | v | ⟨c, v⟩ | k | _ | k
  all_goals
    simp only [realStep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind, simAdv]
  · rcases hph : s.phase
    all_goals first
      | (pdpr_simp; done)
      | skip
    · -- reqSent
      cases hp : s.provPending
      · pdpr_simp
      · obtain ⟨a, ha, hm, hc, hsig⟩ := h3 (Or.inl hp)
        obtain ⟨k1, k2, k3⟩ := ct_facts g catalog hg ha hm hc hsig
        pdpr_simp
    · -- ctSent
      obtain ⟨a, ha, hm, hc, hsig⟩ := h3 (Or.inr (by simp [hph, RPhase.afterCt]))
      obtain ⟨k1, k2, k3⟩ := ct_facts g catalog hg ha hm hc hsig
      pdpr_simp
    · -- bundleSent
      obtain ⟨a, ha, hm, hc, hsig⟩ := h3 (Or.inr (by simp [hph, RPhase.afterCt]))
      obtain ⟨k1, k2, k3⟩ := ct_facts g catalog hg ha hm hc hsig
      have h4' := h4 (by simp [hph, RPhase.afterRcpt])
      pdpr_simp
  all_goals (rcases ha : s.aid with _ | a <;> pdpr_simp)

set_option maxHeartbeats 2000000 in
theorem comm0_party (hg : orderOf g = q) (s : RSt q G AssetId) (hs : InvH g catalog s)
    (p : Party) (x : PIn q AssetId) :
    (realStep g catalog corr0 s (.party p x)).map (Prod.map (fmap corr0) id)
      = (ideal g catalog corr0).step (fmap corr0 s) (.party p x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hs
  rcases p <;> rcases x with a | m
  all_goals
    simp only [realStep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind]
  -- provider / provision
  case provider.provision =>
    rcases ha : s.aid with _ | a
    · rcases hph : s.phase <;> cases hp : s.provPending <;> pdpr_simp
    · by_cases hm : HH g m = catalog a
      · rcases hph : s.phase <;> cases hp : s.provPending
        all_goals first
          | (pdpr_simp; done)
          | skip
        all_goals
          simp_all only [corr0, step, fmap, fF, fS, Fph, Fcontent, handle, route, simLeak, params,
            PMF.pure_map, PMF.pure_bind, PMF.bind_pure, PMF.map_comp, Bool.false_eq_true, if_true,
            if_false, true_and, and_true, not_false_eq_true]
          all_goals
            simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, reduceCtorEq,
              ↓reduceIte, List.append_nil]
            refine congrArg (PMF.bind _) (funext fun k => ?_)
            simp [HH_add g hg, hm, fmap, fF, fS, Fph, Fcontent, corr0]
      · rcases hph : s.phase <;> cases hp : s.provPending <;> pdpr_simp
  all_goals (rcases hph : s.phase <;> cases hp : s.provPending <;> pdpr_simp)

set_option maxHeartbeats 2000000 in
theorem pres0 (hg : orderOf g = q) (s : RSt q G AssetId) (hs : InvH g catalog s) (i : Input q G AssetId) :
    ∀ so ∈ (realStep g catalog corr0 s i).support, InvH g catalog so.1 := by
  intro so hso
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hs
  rcases i with ⟨p, x⟩ | a
  · rcases p <;> rcases x with a | m <;> simp only [realStep] at hso
    case provider.provision =>
      rcases ha : s.aid with _ | a <;> simp only [ha] at hso
      · simp at hso; subst hso; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      · split_ifs at hso with c1 c2
        · simp only [PMF.support_map, Set.mem_image] at hso
          obtain ⟨k, -, rfl⟩ := hso
          simp_all [InvH, RPhase.afterCt, RPhase.afterRcpt]
        · simp only [PMF.support_map, Set.mem_image] at hso
          obtain ⟨k, -, rfl⟩ := hso
          simp_all [InvH, RPhase.afterCt, RPhase.afterRcpt]
        · simp at hso; subst hso; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    all_goals (simp only [PMF.support_pure, Set.mem_singleton_iff] at hso; subst hso)
    all_goals (try split_ifs) <;> simp_all [InvH, RPhase.afterCt, RPhase.afterRcpt, corr0]
  · rcases a with _ | a | v | ⟨c, v⟩ | k | _ | k <;> simp only [realStep] at hso
    all_goals (simp only [PMF.support_pure, Set.mem_singleton_iff] at hso; subst hso)
    · rcases hph : s.phase <;> cases hp : s.provPending <;>
        (try (have hx : s.provPending = true ∨ s.phase.afterCt = true := by
                simp [hph, hp, RPhase.afterCt]
              obtain ⟨a, ha, hm, hc, hsig⟩ := h3 hx
              obtain ⟨k1, k2, k3⟩ := ct_facts g catalog hg ha hm hc hsig)) <;>
        simp_all [InvH, RPhase.afterCt, RPhase.afterRcpt, corr0, verify, settleOut]
    all_goals (rcases ha : s.aid with _ | a) <;> simp_all [InvH, RPhase.afterCt, RPhase.afterRcpt, corr0]

theorem comm0 (hg : orderOf g = q) (s : RSt q G AssetId) (hs : InvH g catalog s)
    (i : Input q G AssetId) :
    (realStep g catalog corr0 s i).map (Prod.map (fmap corr0) id)
      = (ideal g catalog corr0).step (fmap corr0 s) i := by
  rcases i with ⟨p, x⟩ | a
  · exact comm0_party g catalog hg s hs p x
  · exact comm0_adv g catalog hg s hs a

/-- Mapa de estados do caso sem corrupção. -/
noncomputable def map0 (hg : orderOf g = q) :
    StateMap (real g catalog corr0 (q := q) (AssetId := AssetId)) (ideal g catalog corr0) where
  f := fmap corr0
  Inv := InvH g catalog
  init := by
    simp [real, ideal, idealWorld, fmap, fF, fS, Fph, Fcontent, Fpdpr, sim]
  invInit := by simp [InvH, real, RPhase.afterCt, RPhase.afterRcpt]
  comm := comm0 g catalog hg
  pres := pres0 g catalog hg

/-- **Teorema (caso honesto).** Sem corrupção, π_HH emula perfeitamente `F_PDPr`. -/
theorem emulates_honest (hg : orderOf g = q) :
    Emulates (real g catalog corr0 (q := q) (AssetId := AssetId)) (ideal g catalog corr0) :=
  emulates_of_stateMap (map0 g catalog hg)
end DrmFormal.UC.PDPrHH
