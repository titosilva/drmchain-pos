import DrmFormal.UC.PDPrHHMap

/-!
# π_HH emula F_PDPr: no máximo uma parte corrompida

Prova por mapa de estados (`StateMap`), genérica no padrão de corrupção `corr`, sob
a hipótese `AtMostOne corr`. Cobre quatro casos: nenhuma corrupção, provedor
corrompido, cliente corrompido e mediador corrompido.

Onde cada ingrediente entra:

* **homomorfismo** (`HH_add`): com provedor honesto, o simulador calcula
  `σ_P = HH_aid · HH(k)` sem conhecer `m`, e isso é igual a `HH(m + k)`;
* **one-time pad perfeito** (`otp_perfect`): com cliente corrompido, o adversário
  vê `c = m + k`; o simulador sorteia `c` uniforme, e as distribuições coincidem;
* **verificação pelo cliente honesto**: o mediador corrompido só consegue entregar
  conteúdo com a chave certa, e o provedor corrompido só leva o cliente honesto a
  assinar `HH(c)` igual a `σ_P`;
* **ledger publicamente verificável**: o mediador corrompido não publica liquidação
  inválida.
-/

namespace DrmFormal.UC.PDPrHH

open DrmFormal.UC DrmFormal.UC.PDPr DrmFormal.ZModHH

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [DecidableEq G] {q : ℕ} [NeZero q]
variable {AssetId : Type} [DecidableEq AssetId]
variable (g : G) (catalog : AssetId → G) (corr : Corruption)

/-- No máximo uma parte corrompida. -/
def AtMostOne (corr : Corruption) : Prop :=
  (corr .provider = true → corr .client = false ∧ corr .mediator = false) ∧
  (corr .client = true → corr .mediator = false)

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
  (s.phase = .reqRecv → s.provPending = false)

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
  PMF.pure_map, params, failOut, failOutR, AOut.inj, simOk, List.filter])

/-! ## Comutação -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem comm_adv (hg : orderOf g = q) (hc : AtMostOne corr) (s : RSt q G AssetId)
    (hs : Inv g catalog corr s) (a : AdvCmd q G AssetId) :
    (realStep g catalog corr s (.adv a)).map (Prod.map (fmap corr) id)
      = (ideal g catalog corr).step (fmap corr s) (.adv a) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hs
  obtain ⟨hc1, hc2⟩ := hc
  rcases a with _ | a | v | ⟨c, v⟩ | k | _ | k
  all_goals
    simp only [realStep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind, simAdv]
  all_goals
    cases hP : corr .provider <;> cases hC : corr .client <;> cases hM : corr .mediator <;>
      simp only [hP, hC, hM, Bool.true_eq_false, false_implies, true_implies, and_false,
        and_true, false_and, true_and, imp_false, not_true_eq_false] at hc1 hc2 h3 h4 h5 h6 h7 h8 h9 h10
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
  case deliver.true.false.false.ctSent.false.some =>
    by_cases hx : HH g s.c = s.sigP <;> pdpr_simp
  case deliver.false.true.false.bundleSent.false.some =>
    by_cases hx : s.sigC = s.sigP <;> pdpr_simp
  case deliver.false.true.false.bundleSent.true.some =>
    by_cases hx : s.sigC = s.sigP <;> pdpr_simp
  case deliver.true.false.false.bundleSent.false.some =>
    by_cases hx : HH g s.c = catalog a * HH g s.k
    · have hy := HH_sub_of g hg hx
      pdpr_simp
    · pdpr_simp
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

set_option maxHeartbeats 4000000 in
theorem comm_party (hg : orderOf g = q) (hc : AtMostOne corr) (s : RSt q G AssetId)
    (hs : Inv g catalog corr s) (p : Party) (x : PIn q AssetId) :
    (realStep g catalog corr s (.party p x)).map (Prod.map (fmap corr) id)
      = (ideal g catalog corr).step (fmap corr s) (.party p x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hs
  obtain ⟨hc1, hc2⟩ := hc
  rcases p <;> rcases x with a | m
  all_goals
    simp only [realStep, ideal, idealWorld, Fpdpr, sim, toF, PMF.pure_map, PMF.pure_bind]
  all_goals
    cases hP : corr .provider <;> cases hC : corr .client <;> cases hM : corr .mediator <;>
      simp only [hP, hC, hM, Bool.true_eq_false, false_implies, true_implies, and_false,
        and_true, false_and, true_and, imp_false, not_true_eq_false] at hc1 hc2 h3 h4 h5 h6 h7 h8 h9 h10
  all_goals
    rcases hph : s.phase <;> cases hp : s.provPending <;> rcases ha : s.aid with _ | a <;>
    first
      | (pdpr_simp; done)
      | skip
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

/-! ## Preservação do invariante -/

set_option maxHeartbeats 4000000 in
theorem pres (hg : orderOf g = q) (hc : AtMostOne corr) (s : RSt q G AssetId)
    (hs : Inv g catalog corr s) (i : Input q G AssetId) :
    ∀ so ∈ (realStep g catalog corr s i).support, Inv g catalog corr so.1 := by
  intro so hso
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hs
  obtain ⟨hc1, hc2⟩ := hc
  rcases i with ⟨p, x⟩ | a
  · rcases p <;> rcases x with a | m <;> simp only [realStep] at hso
    case provider.provision =>
      rcases ha : s.aid with _ | a <;> simp only [ha] at hso
      · simp at hso; subst hso; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      · split_ifs at hso with c1 c2
        · simp only [PMF.support_map, Set.mem_image] at hso
          obtain ⟨k, -, rfl⟩ := hso
          simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt]
        · simp only [PMF.support_map, Set.mem_image] at hso
          obtain ⟨k, -, rfl⟩ := hso
          simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt]
        · simp at hso; subst hso; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    all_goals (simp only [PMF.support_pure, Set.mem_singleton_iff] at hso; subst hso)
    all_goals (try split_ifs) <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt]
  · rcases a with _ | a | v | ⟨c, v⟩ | k | _ | k <;> simp only [realStep] at hso
    all_goals (simp only [PMF.support_pure, Set.mem_singleton_iff] at hso; subst hso)
    all_goals
      cases hP : corr .provider <;> cases hC : corr .client <;> cases hM : corr .mediator <;>
        simp only [hP, hC, hM, Bool.true_eq_false, false_implies, true_implies, and_false,
          and_true, false_and, true_and, imp_false, not_true_eq_false] at hc1 hc2 h3 h4 h5 h6 h7 h8 h9 h10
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
    case deliver.true.false.false.ctSent.false.some =>
      by_cases hx : HH g s.c = s.sigP <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]
    case deliver.false.true.false.bundleSent.false.some =>
      by_cases hx : s.sigC = s.sigP <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]
    case deliver.false.true.false.bundleSent.true.some =>
      by_cases hx : s.sigC = s.sigP <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]
    case deliver.true.false.false.bundleSent.false.some =>
      by_cases hx : HH g s.c = catalog a * HH g s.k <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]
    case mKey.false.false.true.mHas.false.some =>
      by_cases hx : HH g s.c = catalog a * HH g k <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]
    case mKey.false.false.true.mHas.true.some =>
      by_cases hx : HH g s.c = catalog a * HH g k <;> simp_all [Inv, RPhase.afterCt, RPhase.afterRcpt, verify, settleOut, failOutR]

/-! ## Teorema principal -/

theorem comm (hg : orderOf g = q) (hc : AtMostOne corr) (s : RSt q G AssetId)
    (hs : Inv g catalog corr s) (i : Input q G AssetId) :
    (realStep g catalog corr s i).map (Prod.map (fmap corr) id)
      = (ideal g catalog corr).step (fmap corr s) i := by
  rcases i with ⟨p, x⟩ | a
  · exact comm_party g catalog corr hg hc s hs p x
  · exact comm_adv g catalog corr hg hc s hs a

/-- O mapa de estados real → ideal. -/
noncomputable def stateMap (hg : orderOf g = q) (hc : AtMostOne corr) :
    StateMap (real g catalog corr (q := q) (AssetId := AssetId)) (ideal g catalog corr) where
  f := fmap corr
  Inv := Inv g catalog corr
  init := by
    simp only [real, ideal, idealWorld, fmap, fF, fS, Fph, Fcontent, Fpdpr, sim]
    split_ifs <;> rfl
  invInit := by simp [Inv, real, RPhase.afterCt, RPhase.afterRcpt]
  comm := comm g catalog corr hg hc
  pres := pres g catalog corr hg hc

/-- **Teorema.** Com no máximo uma parte corrompida (estática), o protocolo π_HH no
modelo híbrido (`F_SC`, `F_SIG`, ledger) emula perfeitamente `F_PDPr`: para todo
ambiente e todo horizonte, a distribuição do bit de saída é a mesma nos dois mundos. -/
theorem emulates (hg : orderOf g = q) (hc : AtMostOne corr) :
    Emulates (real g catalog corr (q := q) (AssetId := AssetId)) (ideal g catalog corr) :=
  emulates_of_stateMap (stateMap g catalog corr hg hc)

/-! ### Os quatro casos -/

def honestAll : Corruption := fun _ => false
def only (p : Party) : Corruption := fun p' => decide (p' = p)

theorem atMostOne_honest : AtMostOne honestAll := by simp [AtMostOne, honestAll]
theorem atMostOne_only (p : Party) : AtMostOne (only p) := by
  cases p <;> simp [AtMostOne, only]

theorem emulates_honest (hg : orderOf g = q) :
    Emulates (real g catalog honestAll (q := q) (AssetId := AssetId)) (ideal g catalog honestAll) :=
  emulates g catalog _ hg atMostOne_honest

theorem emulates_corrupt_provider (hg : orderOf g = q) :
    Emulates (real g catalog (only .provider) (q := q) (AssetId := AssetId))
      (ideal g catalog (only .provider)) :=
  emulates g catalog _ hg (atMostOne_only _)

theorem emulates_corrupt_client (hg : orderOf g = q) :
    Emulates (real g catalog (only .client) (q := q) (AssetId := AssetId))
      (ideal g catalog (only .client)) :=
  emulates g catalog _ hg (atMostOne_only _)

theorem emulates_corrupt_mediator (hg : orderOf g = q) :
    Emulates (real g catalog (only .mediator) (q := q) (AssetId := AssetId))
      (ideal g catalog (only .mediator)) :=
  emulates g catalog _ hg (atMostOne_only _)

end DrmFormal.UC.PDPrHH
