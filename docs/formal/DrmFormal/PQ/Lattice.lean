import DrmFormal.UC.Distance
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic

/-!
# Primitivas pós-quânticas: hash homomórfico em reticulados

Substituímos `HH(x) = g^x`, que Shor quebra, por um hash do tipo Ajtai/SWIFFT:

  `H_A(x) = A · x mod q`,  `A ∈ ℤ_q^{n×L}` pública,  `x ∈ ℤ^L` curto.

* `H_add`: `H` é homomórfico, então as checagens do mediador e do cliente ficam
  lineares: `σ_P = H_a + H(k)` e `H(c) = H_a + H(k)`.
* **Binding vale só para entradas curtas** e só computacionalmente (SIS). Se o
  mediador libera `k' ≠ k` que passa na checagem do cliente, com `‖k‖∞, ‖k'‖∞ ≤ B`,
  então `k − k'` é uma solução de SIS de norma `≤ 2B` (`binding_to_SIS`). Essa é a
  redução: quem quebra o binding resolve SIS.
* **A checagem de norma é necessária** (`no_norm_check_attack`): sem ela,
  `k' = k + q·eᵢ` passa na checagem e o cliente decifra `m − q·eᵢ ≠ m`. É o mesmo
  estouro modular do gap 1, agora em reticulados.
* **Noise flooding** (`flood_bound`): com `k` uniforme na caixa `[-B, B]^L`, a
  distribuição de `c = m + k` está a distância ℓ₁ no máximo `2·∑ᵢ|mᵢ| / (2B+1)` da
  distribuição de `k`. O OTP deixa de ser perfeito, mas o erro é controlado.
-/

namespace DrmFormal.PQ

open DrmFormal.UC PMF ENNReal

set_option linter.deprecated false

/-! ## O hash -/

section Hash

variable {n L q : ℕ}

/-- Vetores de entrada: `ℤ^L`. -/
abbrev Vec (L : ℕ) := Fin L → ℤ

/-- `H_A(x) = A · (x mod q)`. -/
def H (A : Matrix (Fin n) (Fin L) (ZMod q)) (x : Vec L) : Fin n → ZMod q :=
  A.mulVec fun i => (x i : ZMod q)

theorem H_add (A : Matrix (Fin n) (Fin L) (ZMod q)) (x y : Vec L) :
    H A (x + y) = H A x + H A y := by
  unfold H
  rw [← Matrix.mulVec_add]
  congr 1
  funext i
  simp

theorem H_sub (A : Matrix (Fin n) (Fin L) (ZMod q)) (x y : Vec L) :
    H A (x - y) = H A x - H A y := by
  have := H_add A (x - y) y
  rw [sub_add_cancel] at this
  rw [this]; abel

/-- Norma infinito limitada por `β`. -/
def Short (β : ℕ) (x : Vec L) : Prop := ∀ i, |x i| ≤ β

/-- Solução do problema SIS: vetor curto, não nulo, no núcleo de `H_A`. -/
def SISsol (A : Matrix (Fin n) (Fin L) (ZMod q)) (β : ℕ) (v : Vec L) : Prop :=
  v ≠ 0 ∧ Short β v ∧ H A v = 0

/-- **Redução ao SIS.** Provedor honesto, `c = m + k`. Se o cliente aceita uma chave
`k' ≠ k` (checagem linear e de norma), então `k − k'` resolve SIS com `β = 2B`. -/
theorem binding_to_SIS (A : Matrix (Fin n) (Fin L) (ZMod q)) (B : ℕ) (m k k' : Vec L)
    (hk : Short B k) (hk' : Short B k') (hne : k' ≠ k)
    (hcheck : H A (m + k) = H A m + H A k') : SISsol A (2 * B) (k - k') := by
  refine ⟨sub_ne_zero.mpr (Ne.symm hne), ?_, ?_⟩
  · intro i
    have h1 := hk i; have h2 := hk' i
    simp only [Pi.sub_apply]
    calc |k i - k' i| ≤ |k i| + |k' i| := abs_sub _ _
      _ ≤ B + B := add_le_add h1 h2
      _ = ((2 * B : ℕ) : ℤ) := by push_cast; ring
  · rw [H_add] at hcheck
    rw [H_sub]
    exact sub_eq_zero.mpr (add_left_cancel hcheck)

/-- Consequência: se não há solução de SIS de norma `2B`, toda chave aceita é a
correta, e o cliente decifra exatamente `m`. -/
theorem accepted_key_correct (A : Matrix (Fin n) (Fin L) (ZMod q)) (B : ℕ) (m k k' : Vec L)
    (hSIS : ∀ v, ¬ SISsol A (2 * B) v) (hk : Short B k) (hk' : Short B k')
    (hcheck : H A (m + k) = H A m + H A k') : (m + k) - k' = m := by
  by_cases hne : k' = k
  · subst hne; abel
  · exact absurd (binding_to_SIS A B m k k' hk hk' hne hcheck) (hSIS _)

/-- **A checagem de norma é necessária.** Sem ela, `k' = k + q·eᵢ` passa na checagem
linear, e o cliente decifra `m − q·eᵢ ≠ m`. -/
theorem no_norm_check_attack (A : Matrix (Fin n) (Fin L) (ZMod q)) (hq : q ≠ 0)
    (m k : Vec L) (i : Fin L) :
    let k' : Vec L := k + Pi.single i (q : ℤ)
    H A (m + k) = H A m + H A k' ∧ (m + k) - k' ≠ m := by
  intro k'
  refine ⟨?_, ?_⟩
  · have hz : H A (Pi.single i (q : ℤ)) = 0 := by
      unfold H
      have : (fun j => ((Pi.single i (q : ℤ) : Vec L) j : ZMod q)) = 0 := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_apply, hj]
      rw [this, Matrix.mulVec_zero]
    rw [H_add, H_add, hz, add_zero]
  · intro h
    have h2 : (m + k) - k' = m - Pi.single i (q : ℤ) := by
      simp only [k']; abel
    rw [h2] at h
    have h3 := congrFun h i
    simp at h3
    exact hq (by exact_mod_cast h3)

end Hash

/-! ## Noise flooding -/

section Flood

theorem card_Icc (B : ℕ) : (Finset.Icc (-(B : ℤ)) B).card = 2 * B + 1 := by
  rw [Int.card_Icc]; omega

/-- Uniforme em `[-B, B] ⊂ ℤ`. -/
noncomputable def U (B : ℕ) : PMF ℤ :=
  PMF.ofFinset (fun x => if -(B : ℤ) ≤ x ∧ x ≤ B then ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0)
    (Finset.Icc (-(B : ℤ)) B)
    (by
      rw [Finset.sum_congr rfl (g := fun _ => ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹)
        (fun x hx => by rw [Finset.mem_Icc] at hx; simp [hx])]
      rw [Finset.sum_const, card_Icc, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by simp) (by exact_mod_cast ENNReal.natCast_ne_top _))
    (fun x hx => by rw [Finset.mem_Icc] at hx; simp [hx])

theorem U_apply (B : ℕ) (x : ℤ) :
    U B x = if -(B : ℤ) ≤ x ∧ x ≤ B then ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := rfl

/-- Translação de uma distribuição em `ℤ`. -/
noncomputable def shift (t : ℤ) (p : PMF ℤ) : PMF ℤ := p.map (t + ·)

theorem shift_apply (t : ℤ) (p : PMF ℤ) (x : ℤ) : shift t p x = p (x - t) := by
  unfold shift
  rw [PMF.map_apply, tsum_eq_single (x - t)]
  · simp
  · intro b hb
    have : x ≠ t + b := fun h => hb (by omega)
    simp [this]

theorem shift_shift (s t : ℤ) (p : PMF ℤ) : shift s (shift t p) = shift (s + t) p := by
  unfold shift
  rw [PMF.map_comp]
  congr 1
  funext x
  simp only [Function.comp]
  ring

theorem shift_zero (p : PMF ℤ) : shift 0 p = p := by
  unfold shift; simp only [zero_add]; exact PMF.map_id p

/-- Deslocar a uniforme de uma unidade custa `2/(2B+1)`. -/
theorem dist_shift_one (B : ℕ) : dist₁ (shift 1 (U B)) (U B) ≤ 2 * ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  set N : ℝ≥0∞ := ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹
  have e1 : ∀ x : ℤ, U B (x - 1) - U B x = if x = (B : ℤ) + 1 then N else 0 := by
    intro x
    rw [U_apply, U_apply]
    by_cases hx : x = (B : ℤ) + 1
    · subst hx; simp [N]
    · simp only [hx, if_false]
      split_ifs with h1 h2 <;> simp
      omega
  have e2 : ∀ x : ℤ, U B x - U B (x - 1) = if x = -(B : ℤ) then N else 0 := by
    intro x
    rw [U_apply, U_apply]
    by_cases hx : x = -(B : ℤ)
    · subst hx; simp [N]
    · simp only [hx, if_false]
      split_ifs with h1 h2 <;> simp
      omega
  unfold dist₁
  simp only [shift_apply, e1, e2]
  rw [ENNReal.tsum_add, tsum_ite_eq, tsum_ite_eq]
  rw [two_mul]

/-- **Cota do flooding em uma coordenada.** -/
theorem dist_shift (B : ℕ) (t : ℤ) :
    dist₁ (shift t (U B)) (U B) ≤ t.natAbs * (2 * ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
  set δ := 2 * ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹
  -- translações por naturais
  have hnat : ∀ s : ℕ, dist₁ (shift s (U B)) (U B) ≤ s * δ := by
    intro s
    induction s with
    | zero => simp [shift_zero, dist₁_self]
    | succ s ih =>
      have h1 : dist₁ (shift ((s + 1 : ℕ) : ℤ) (U B)) (shift s (U B)) ≤ δ := by
        have : shift ((s + 1 : ℕ) : ℤ) (U B) = shift s (shift 1 (U B)) := by
          rw [shift_shift]; push_cast; ring_nf
        rw [this]
        exact (dist₁_map _ _ _).trans (dist_shift_one B)
      calc _ ≤ _ := dist₁_triangle _ (shift s (U B)) _
        _ ≤ δ + s * δ := add_le_add h1 ih
        _ = ((s + 1 : ℕ) : ℝ≥0∞) * δ := by push_cast; ring
  obtain ⟨s, rfl | rfl⟩ := Int.eq_nat_or_neg t
  · simpa using hnat s
  · -- `t = −s`: transladar ambos os lados por `−s`
    have e : U B = shift (-(s : ℤ)) (shift s (U B)) := by
      rw [shift_shift]; simp [shift_zero]
    calc dist₁ (shift (-(s : ℤ)) (U B)) (U B)
        = dist₁ (shift (-(s : ℤ)) (U B)) (shift (-(s : ℤ)) (shift s (U B))) := by rw [← e]
      _ ≤ dist₁ (U B) (shift s (U B)) := dist₁_map _ _ _
      _ = dist₁ (shift s (U B)) (U B) := dist₁_comm _ _
      _ ≤ s * δ := hnat _
      _ = _ := by simp

/-- `Fin.cons` com tipos não dependentes. -/
def consV {L : ℕ} (a : ℤ) (x : Vec L) : Vec (L + 1) := Fin.cons a x

/-- Uniforme na caixa `[-B, B]^L`, coordenada a coordenada. -/
noncomputable def box (B : ℕ) : (L : ℕ) → PMF (Vec L)
  | 0 => PMF.pure 0
  | L + 1 => (U B).bind fun a => (box B L).map (consV a)

theorem cons_add {L : ℕ} (a b : ℤ) (x y : Vec L) :
    (Fin.cons a x : Vec (L + 1)) + Fin.cons b y = Fin.cons (a + b) (x + y) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Transladar a caixa por `m`. -/
noncomputable def shiftV {L : ℕ} (m : Vec L) (p : PMF (Vec L)) : PMF (Vec L) := p.map (m + ·)

/-- **Noise flooding.** `c = m + k` com `k` na caixa está a distância ℓ₁ no máximo
`(∑ᵢ |mᵢ|) · 2/(2B+1)` de `k`. -/
theorem flood_bound (B : ℕ) : ∀ (L : ℕ) (m : Vec L),
    dist₁ (shiftV m (box B L)) (box B L) ≤
      (∑ i, (m i).natAbs : ℕ) * (2 * ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
  intro L
  induction L with
  | zero =>
    intro m
    have : shiftV m (box B 0) = box B 0 := by
      simp only [shiftV, box, PMF.pure_map]
      congr 1
      funext i
      exact i.elim0
    rw [this, dist₁_self]
    simp
  | succ L ih =>
    intro m
    have hsplit : shiftV m (box B (L + 1)) =
        (shift (m 0) (U B)).bind fun a => (shiftV (Fin.tail m) (box B L)).map (consV a) := by
      simp only [shiftV, shift, box, PMF.map_bind, PMF.bind_map, PMF.map_comp]
      congr 1
      funext a
      congr 1
      funext x
      simp only [Function.comp]
      conv_lhs => rw [← Fin.cons_self_tail m]
      simp only [consV]
      rw [cons_add]
    rw [hsplit]
    refine (dist₁_bind _ _ _ _).trans ?_
    have hc : ∀ a, dist₁ ((shiftV (Fin.tail m) (box B L)).map (consV a))
        ((box B L).map (consV a)) ≤
        (∑ i, (Fin.tail m i).natAbs : ℕ) * (2 * ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹) :=
      fun a => (dist₁_map _ _ _).trans (ih (Fin.tail m))
    have hsum : ∑' a, (shift (m 0) (U B)) a *
        dist₁ ((shiftV (Fin.tail m) (box B L)).map (consV a)) ((box B L).map (consV a)) ≤
        (∑ i, (Fin.tail m i).natAbs : ℕ) * (2 * ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹) :=
      tsum_mul_le _ _ _ fun a _ => hc a
    calc _ ≤ _ := add_le_add (dist_shift B (m 0)) hsum
      _ = _ := by
        rw [Fin.sum_univ_succ]
        push_cast
        simp only [Fin.tail]
        ring

end Flood

end DrmFormal.PQ
