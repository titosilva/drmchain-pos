import DrmFormal.UC.Basic
import DrmFormal.UC.Safety
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Critério de emulação por mapa de estados

Para provar `Emulates π φ` basta exibir uma função `f : π.St → φ.St` tal que

* `f` leva o estado inicial de `π` no de `φ`;
* em todo estado `s` que satisfaz um invariante `Inv`, e para toda entrada `i`,
  **a imagem por `f` da distribuição do passo de `π` é a distribuição do passo de
  `φ` em `f s`**, com as mesmas saídas;
* o invariante vale no início e é preservado em todo resultado possível.

É a técnica clássica de simulação probabilística: `f` "esquece" o que o mundo real
tem a mais (o conteúdo secreto) e os passos aleatórios de `π` são empurrados para
os de `φ` (por exemplo, `k ↦ m + k` leva a uniforme na uniforme). O teorema vale
para **todo** ambiente e todo número de ativações.
-/

namespace DrmFormal.UC

open PMF

/-- Duas continuações que coincidem no suporte dão o mesmo `bind`. -/
theorem PMF.bind_congr_support {α β : Type} (p : PMF α) (g h : α → PMF β)
    (hgh : ∀ a ∈ p.support, g a = h a) : p.bind g = p.bind h := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [hgh a ha]
  · rw [(PMF.apply_eq_zero_iff p a).mpr ha, zero_mul, zero_mul]

/-- Hipóteses do critério. -/
structure StateMap {I O : Type} (π φ : Machine I O) where
  f      : π.St → φ.St
  Inv    : π.St → Prop
  init   : f π.init = φ.init
  invInit : Inv π.init
  /-- O passo empurrado por `f` é o passo de `φ`. -/
  comm   : ∀ s, Inv s → ∀ i, (π.step s i).map (Prod.map f id) = φ.step (f s) i
  /-- O invariante é preservado em todo resultado possível. -/
  pres   : ∀ s, Inv s → ∀ i, ∀ so ∈ (π.step s i).support, Inv so.1

theorem exec_eq_of_stateMap {I O : Type} {π φ : Machine I O} (M : StateMap π φ)
    (Z : Env I O) (n : ℕ) : ∀ s z, M.Inv s → exec π Z n s z = exec φ Z n (M.f s) z := by
  induction n with
  | zero => intro s z _; rfl
  | succ n ih =>
    intro s z hs
    simp only [exec]
    congr 1
    funext iz
    rw [← M.comm s hs iz.1, PMF.bind_map]
    apply PMF.bind_congr_support
    intro so hso
    exact ih so.1 _ (M.pres s hs iz.1 so hso)

/-- **Critério de emulação.** -/
theorem emulates_of_stateMap {I O : Type} {π φ : Machine I O} (M : StateMap π φ) :
    Emulates π φ := by
  intro Z n
  unfold output
  rw [exec_eq_of_stateMap M Z n _ _ M.invInit, M.init]

/-- Um mapa de estados leva estados alcançáveis a estados alcançáveis que satisfazem o
invariante. Com isso, invariantes da funcionalidade ideal valem, via `f`, nos estados
alcançáveis do protocolo real. -/
theorem StateMap.reach {I O : Type} {π φ : Machine I O} (M : StateMap π φ) {s : π.St}
    (h : MReach π s) : M.Inv s ∧ MReach φ (M.f s) := by
  induction h with
  | init => exact ⟨M.invInit, M.init ▸ .init⟩
  | @step s' i so hs hso ih =>
    obtain ⟨hinv, hr⟩ := ih
    refine ⟨M.pres _ hinv i so hso, ?_⟩
    have hmem : (M.f so.1, so.2) ∈ (φ.step (M.f s') i).support := by
      rw [← M.comm _ hinv i, PMF.support_map]
      exact ⟨so, hso, rfl⟩
    exact .step i (M.f so.1, so.2) hr hmem

end DrmFormal.UC
