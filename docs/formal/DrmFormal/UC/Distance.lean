import DrmFormal.UC.Safety
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Distância estatística e emulação aproximada

Para instanciar o protocolo com primitivas pós-quânticas, a emulação deixa de ser
perfeita. O *noise flooding* dá distância estatística pequena, e o binding do hash
em reticulados vale só até um evento ruim (achar uma solução de SIS). Este arquivo
dá as ferramentas genéricas.

* `dist₁ p q = ∑ₓ |p x − q x|`, a distância ℓ₁ entre `PMF`s (o dobro da distância de
  variação total), em `ℝ≥0∞`.
* `dist₁_bind`: `dist₁ (p >>= f) (q >>= g) ≤ dist₁ p q + E_p[dist₁ (f a) (g a)]`. É o
  lema central, e todos os outros saem dele.
* `ApproxStateMap δ`: mapa de estados em que cada passo comuta só a menos de `δ`.
  O teorema `approx_exec` dá `dist₁ ≤ n·δ` após `n` ativações.
* `until_bad`: duas máquinas que só diferem em entradas "ruins" têm execuções a
  distância no máximo `2·Pr[uma entrada ruim ocorre]` (lema fundamental do game
  hopping).
-/

namespace DrmFormal.UC

open PMF ENNReal Classical

set_option linter.deprecated false

/-! ## Distância ℓ₁ -/

section Dist

variable {α β : Type}

/-- Distância ℓ₁ entre distribuições: `∑ₓ |p x − q x|`, escrita sem subtração com sinal. -/
noncomputable def dist₁ (p q : PMF α) : ℝ≥0∞ := ∑' x, ((p x - q x) + (q x - p x))

theorem dist₁_comm (p q : PMF α) : dist₁ p q = dist₁ q p := by
  unfold dist₁; congr 1; funext x; exact add_comm _ _

theorem dist₁_self (p : PMF α) : dist₁ p p = 0 := by simp [dist₁]

theorem dist₁_le_two (p q : PMF α) : dist₁ p q ≤ 2 := by
  unfold dist₁
  calc ∑' x, ((p x - q x) + (q x - p x)) ≤ ∑' x, (p x + q x) :=
        ENNReal.tsum_le_tsum fun x => add_le_add tsub_le_self tsub_le_self
    _ = 2 := by rw [ENNReal.tsum_add, PMF.tsum_coe, PMF.tsum_coe]; norm_num

theorem dist₁_triangle (p q r : PMF α) : dist₁ p r ≤ dist₁ p q + dist₁ q r := by
  unfold dist₁
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  calc (p x - r x) + (r x - p x)
      ≤ ((p x - q x) + (q x - r x)) + ((r x - q x) + (q x - p x)) :=
        add_le_add (tsub_le_tsub_add_tsub) (tsub_le_tsub_add_tsub)
    _ = ((p x - q x) + (q x - p x)) + ((q x - r x) + (r x - q x)) := by ring

/-- A probabilidade de um ponto difere no máximo pela distância. -/
theorem apply_le_add_dist₁ (p q : PMF α) (a : α) : p a ≤ q a + dist₁ p q := by
  calc p a ≤ q a + (p a - q a) := le_add_tsub
    _ ≤ q a + dist₁ p q := by
      gcongr
      exact le_trans le_self_add (ENNReal.le_tsum (f := fun x => (p x - q x) + (q x - p x)) a)

/-- Desigualdade pontual usada em `dist₁_bind`. -/
private theorem mul_sub_le (p q f g : ℝ≥0∞) : p * f - q * g ≤ p * (f - g) + (p - q) * g := by
  rw [tsub_le_iff_left]
  calc p * f ≤ p * (g + (f - g)) := by gcongr; exact le_add_tsub
    _ = p * g + p * (f - g) := by ring
    _ ≤ (q + (p - q)) * g + p * (f - g) := by gcongr; exact le_add_tsub
    _ = q * g + (p * (f - g) + (p - q) * g) := by ring

private theorem tsum_sub_le (u v : α → ℝ≥0∞) : (∑' a, u a) - ∑' a, v a ≤ ∑' a, (u a - v a) := by
  rw [tsub_le_iff_left, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun a => le_add_tsub

/-- **Lema central.** -/
theorem dist₁_bind (p q : PMF α) (f g : α → PMF β) :
    dist₁ (p.bind f) (q.bind g) ≤ dist₁ p q + ∑' a, p a * dist₁ (f a) (g a) := by
  unfold dist₁
  simp only [PMF.bind_apply]
  -- cada parcela, ponto a ponto
  have h1 : ∀ y, (∑' a, p a * f a y) - (∑' a, q a * g a y) ≤
      ∑' a, (p a * (f a y - g a y) + (p a - q a) * g a y) := fun y =>
    (tsum_sub_le _ _).trans (ENNReal.tsum_le_tsum fun a => mul_sub_le _ _ _ _)
  have h2 : ∀ y, (∑' a, q a * g a y) - (∑' a, p a * f a y) ≤
      ∑' a, ((q a - p a) * g a y + p a * (g a y - f a y)) := fun y => by
    refine (tsum_sub_le _ _).trans (ENNReal.tsum_le_tsum fun a => ?_)
    rw [tsub_le_iff_left]
    calc q a * g a y ≤ (p a + (q a - p a)) * g a y := by gcongr; exact le_add_tsub
      _ = p a * g a y + (q a - p a) * g a y := by ring
      _ ≤ p a * (f a y + (g a y - f a y)) + (q a - p a) * g a y := by gcongr; exact le_add_tsub
      _ = p a * f a y + ((q a - p a) * g a y + p a * (g a y - f a y)) := by ring
  calc ∑' y, ((∑' a, p a * f a y) - (∑' a, q a * g a y) +
          ((∑' a, q a * g a y) - (∑' a, p a * f a y)))
      ≤ ∑' y, ∑' a, ((p a - q a) * g a y + (q a - p a) * g a y +
          p a * ((f a y - g a y) + (g a y - f a y))) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        refine (add_le_add (h1 y) (h2 y)).trans ?_
        rw [← ENNReal.tsum_add]
        refine ENNReal.tsum_le_tsum fun a => le_of_eq ?_
        ring
    _ = ∑' a, (((p a - q a) + (q a - p a)) * ∑' y, g a y +
          p a * ∑' y, ((f a y - g a y) + (g a y - f a y))) := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun a => ?_
        rw [ENNReal.tsum_mul_left.symm, ENNReal.tsum_mul_left.symm, ← ENNReal.tsum_add]
        refine tsum_congr fun y => by ring
    _ = ∑' a, ((p a - q a) + (q a - p a)) + ∑' a, p a * ∑' y, ((f a y - g a y) + (g a y - f a y)) := by
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun a => ?_
        rw [PMF.tsum_coe, mul_one]

/-- Mesma continuação: a distância não aumenta. -/
theorem dist₁_bind_left (p q : PMF α) (f : α → PMF β) :
    dist₁ (p.bind f) (q.bind f) ≤ dist₁ p q := by
  refine (dist₁_bind p q f f).trans ?_
  simp [dist₁_self]

theorem dist₁_map (p q : PMF α) (f : α → β) : dist₁ (p.map f) (q.map f) ≤ dist₁ p q := by
  simp only [PMF.map]
  exact dist₁_bind_left p q _

/-- Média de uma cota uniforme no suporte. -/
theorem tsum_mul_le (p : PMF α) (h : α → ℝ≥0∞) (c : ℝ≥0∞) (hc : ∀ a ∈ p.support, h a ≤ c) :
    ∑' a, p a * h a ≤ c := by
  calc ∑' a, p a * h a ≤ ∑' a, p a * c := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        by_cases ha : a ∈ p.support
        · gcongr; exact hc a ha
        · rw [(PMF.apply_eq_zero_iff p a).mpr ha]; simp
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Mesma primeira etapa, continuações próximas no suporte. -/
theorem dist₁_bind_right (p : PMF α) (f g : α → PMF β) (c : ℝ≥0∞)
    (h : ∀ a ∈ p.support, dist₁ (f a) (g a) ≤ c) : dist₁ (p.bind f) (p.bind g) ≤ c := by
  refine (dist₁_bind p p f g).trans ?_
  rw [dist₁_self, zero_add]
  exact tsum_mul_le p _ c h

end Dist

/-! ## Emulação aproximada -/

variable {I O : Type}

/-- `π` emula `φ` a menos de `ε n` após `n` ativações, para todo ambiente. -/
def AEmulates (ε : ℕ → ℝ≥0∞) (π φ : Machine I O) : Prop :=
  ∀ (Z : Env I O) (n : ℕ), dist₁ (output π Z n) (output φ Z n) ≤ ε n

/-- A vantagem de qualquer ambiente é limitada pela distância. -/
theorem AEmulates.advantage {ε : ℕ → ℝ≥0∞} {π φ : Machine I O} (h : AEmulates ε π φ)
    (Z : Env I O) (n : ℕ) : output π Z n true ≤ output φ Z n true + ε n :=
  (apply_le_add_dist₁ _ _ true).trans (add_le_add le_rfl (h Z n))

theorem AEmulates.trans {ε ε' : ℕ → ℝ≥0∞} {π φ ψ : Machine I O} (h₁ : AEmulates ε π φ)
    (h₂ : AEmulates ε' φ ψ) : AEmulates (fun n => ε n + ε' n) π ψ :=
  fun Z n => (dist₁_triangle _ _ _).trans (add_le_add (h₁ Z n) (h₂ Z n))

theorem Emulates.aemulates {π φ : Machine I O} (h : Emulates π φ) : AEmulates (fun _ => 0) π φ :=
  fun Z n => by rw [h Z n, dist₁_self]

/-- Mapa de estados em que a comutação vale a menos de `δ` por ativação. -/
structure ApproxStateMap (δ : ℝ≥0∞) (π φ : Machine I O) where
  f       : π.St → φ.St
  Inv     : π.St → Prop
  init    : f π.init = φ.init
  invInit : Inv π.init
  comm    : ∀ s, Inv s → ∀ i,
    dist₁ ((π.step s i).map fun so => (f so.1, so.2)) (φ.step (f s) i) ≤ δ
  pres    : ∀ s, Inv s → ∀ i, ∀ so ∈ (π.step s i).support, Inv so.1

theorem approx_exec {δ : ℝ≥0∞} {π φ : Machine I O} (M : ApproxStateMap δ π φ) (Z : Env I O) :
    ∀ n s z, M.Inv s → dist₁ (exec π Z n s z) (exec φ Z n (M.f s) z) ≤ n * δ := by
  intro n
  induction n with
  | zero => intro s z _; simp [exec, dist₁_self]
  | succ n ih =>
    intro s z hs
    simp only [exec]
    refine dist₁_bind_right _ _ _ _ fun iz _ => ?_
    -- passo do real seguido do ideal a partir de `f`, depois comparação dos passos
    have hA : dist₁ ((π.step s iz.1).bind fun so => exec π Z n so.1 (Z.observe iz.2 so.2))
        ((π.step s iz.1).bind fun so => exec φ Z n (M.f so.1) (Z.observe iz.2 so.2)) ≤ n * δ :=
      dist₁_bind_right _ _ _ _ fun so hso => ih _ _ (M.pres s hs iz.1 so hso)
    have hB : dist₁ ((π.step s iz.1).bind fun so => exec φ Z n (M.f so.1) (Z.observe iz.2 so.2))
        ((φ.step (M.f s) iz.1).bind fun so => exec φ Z n so.1 (Z.observe iz.2 so.2)) ≤ δ := by
      have e : ((π.step s iz.1).bind fun so => exec φ Z n (M.f so.1) (Z.observe iz.2 so.2)) =
          ((π.step s iz.1).map fun so => (M.f so.1, so.2)).bind
            fun so => exec φ Z n so.1 (Z.observe iz.2 so.2) := by
        rw [PMF.bind_map]; rfl
      rw [e]
      exact (dist₁_bind_left _ _ _).trans (M.comm s hs iz.1)
    calc _ ≤ _ := dist₁_triangle _ _ _
      _ ≤ n * δ + δ := add_le_add hA hB
      _ = (n + 1 : ℕ) * δ := by push_cast; ring

/-- **Mapa aproximado ⇒ emulação aproximada**, com erro `n·δ`. -/
theorem aemulates_of_approxStateMap {δ : ℝ≥0∞} {π φ : Machine I O} (M : ApproxStateMap δ π φ) :
    AEmulates (fun n => n * δ) π φ := by
  intro Z n
  have h := approx_exec M Z n π.init Z.init M.invInit
  rw [M.init] at h
  exact h

/-! ## Idêntico até o evento ruim -/

/-- Probabilidade de o ambiente, em `n` ativações contra `π`, dar uma entrada ruim. -/
noncomputable def pBad (π : Machine I O) (Bad : π.St → I → Prop) (Z : Env I O) :
    ℕ → π.St → Z.St → ℝ≥0∞
  | 0, _, _ => 0
  | n + 1, s, z => ∑' iz, Z.next z iz *
      (if Bad s iz.1 then 1 else ∑' so, π.step s iz.1 so * pBad π Bad Z n so.1 (Z.observe iz.2 so.2))

/-- **Lema fundamental.** Se `π'` tem os mesmos estados de `π` e o mesmo passo fora das
entradas ruins, as execuções ficam a distância no máximo `2·pBad`. -/
theorem until_bad (π : Machine I O) (step' : π.St → I → PMF (π.St × List O))
    (Bad : π.St → I → Prop) (hsame : ∀ s i, ¬ Bad s i → step' s i = π.step s i)
    (Z : Env I O) :
    ∀ n s z, dist₁ (exec π Z n s z) (exec ⟨π.St, π.init, step'⟩ Z n s z) ≤
      2 * pBad π Bad Z n s z := by
  intro n
  induction n with
  | zero => intro s z; simp [exec, dist₁_self]
  | succ n ih =>
    intro s z
    simp only [exec, pBad]
    refine (dist₁_bind _ _ _ _).trans ?_
    rw [dist₁_self, zero_add, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun iz => ?_
    rw [mul_left_comm]
    gcongr
    split_ifs with hb
    · rw [mul_one]; exact dist₁_le_two _ _
    · rw [hsame s iz.1 hb]
      refine (dist₁_bind _ _ _ _).trans ?_
      rw [dist₁_self, zero_add, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun so => ?_
      rw [mul_left_comm]
      gcongr
      exact ih _ _

end DrmFormal.UC
