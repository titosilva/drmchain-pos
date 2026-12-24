import DrmFormal.PQ.Lattice
import DrmFormal.PQ.PDPrLProof

/-!
# Instância em reticulados (Ajtai/SIS)

`H(x) = A·x mod q`, chaves uniformes na caixa `[-B, B]^L`, conteúdo com `‖m‖∞ ≤ M`.

* `lattice_good`: as hipóteses do esquema valem com `δ = L·M·2/(2B+1)`.
* `lattice_bad_SIS`: o evento ruim, num estado alcançável, entrega uma solução SIS
  de norma `2B` para `A`.
* `lattice_close_ideal`: o teorema principal especializado.

Com `B ≥ L·M·2^λ`, `δ ≤ 2^{1-λ}` por passo; `Pr[Bad]` é limitado pela vantagem de
quebrar SIS (a redução é a função `bad_kernel`, que extrai a solução do estado).
-/

namespace DrmFormal.PQ

open DrmFormal.UC DrmFormal.UC.PDPr DrmFormal.PQ.PDPrL

set_option linter.unusedSectionVars false

variable {n L q : ℕ}

theorem H_zero (A : Matrix (Fin n) (Fin L) (ZMod q)) : H A 0 = 0 := by
  show A.mulVec (fun i => ((0 : ℤ) : ZMod q)) = 0
  simp only [Int.cast_zero]; exact Matrix.mulVec_zero A

instance (β : ℕ) (x : Vec L) : Decidable (Short β x) := by unfold Short; infer_instance

/-- `H_A` como homomorfismo. -/
def HA (A : Matrix (Fin n) (Fin L) (ZMod q)) : Vec L →+ (Fin n → ZMod q) where
  toFun    := H A
  map_zero' := H_zero A
  map_add' := H_add A

noncomputable def latticeScheme (A : Matrix (Fin n) (Fin L) (ZMod q)) (B M : ℕ) :
    Scheme (Vec L) (Fin n → ZMod q) where
  H   := HA A
  κ   := box B L
  okM := fun x => decide (Short M x)
  okK := fun x => decide (Short B x)
  okC := fun x => decide (Short (M + B) x)

theorem U_support (B : ℕ) (x : ℤ) (hx : x ∈ (U B).support) : |x| ≤ B := by
  rw [PMF.mem_support_iff, U_apply] at hx
  split_ifs at hx with h
  · exact abs_le.mpr h
  · exact absurd rfl hx

theorem box_support (B : ℕ) : ∀ (L : ℕ) (x : Vec L), x ∈ (box B L).support → Short B x := by
  intro L
  induction L with
  | zero => intro x _ i; exact i.elim0
  | succ L ih =>
    intro x hx
    simp only [box, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨a, ha, y, hy, rfl⟩ := hx
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [consV] using U_support B a ha
    · simpa [consV] using ih y hy j

theorem sum_natAbs_le (M : ℕ) (m : Vec L) (hm : Short M m) :
    (∑ i, (m i).natAbs : ℕ) ≤ L * M := by
  calc (∑ i, (m i).natAbs : ℕ) ≤ ∑ _i : Fin L, M :=
        Finset.sum_le_sum fun i _ => by
          have h : ((m i).natAbs : ℤ) ≤ M := by rw [Int.natCast_natAbs]; exact hm i
          exact_mod_cast h
    _ = L * M := by simp

/-- Hipóteses do esquema no reticulado. -/
theorem lattice_good (A : Matrix (Fin n) (Fin L) (ZMod q)) (B M : ℕ) :
    (latticeScheme A B M).Good ((L * M : ℕ) * (2 * ((2 * B + 1 : ℕ) : ENNReal)⁻¹)) where
  key_ok := by
    intro k hk
    simpa [latticeScheme] using box_support B L k hk
  ct_ok := by
    intro m k hm hk
    simp only [latticeScheme, decide_eq_true_eq] at hm hk ⊢
    intro i
    have := abs_add_le (m i) (k i)
    have h1 := hm i; have h2 := hk i
    simp only [Pi.add_apply]; push_cast; linarith
  flood := by
    intro m hm
    simp only [latticeScheme, decide_eq_true_eq] at hm ⊢
    refine (flood_bound B L m).trans ?_
    gcongr
    exact_mod_cast sum_natAbs_le M m hm

/-- **Evento ruim ⇒ SIS.** -/
theorem lattice_bad_SIS (A : Matrix (Fin n) (Fin L) (ZMod q)) (B M : ℕ)
    {AssetId : Type} [DecidableEq AssetId] (catalog : AssetId → (Fin n → ZMod q))
    (corr : Corruption) (s : RSt (Vec L) (Fin n → ZMod q) AssetId)
    (hs : PDPrL.Inv (latticeScheme A B M) catalog corr s) (i : PDPrL.Input (Vec L) (Fin n → ZMod q) AssetId)
    (hb : PDPrL.Bad (latticeScheme A B M) catalog corr s i) :
    ∃ v, SISsol A (2 * B) v := by
  obtain ⟨k, k', hne, hk, hk', h0⟩ := bad_kernel _ catalog corr s hs i hb
  simp only [latticeScheme, decide_eq_true_eq] at hk hk'
  refine ⟨k - k', binding_to_SIS A B 0 k k' hk hk' (Ne.symm hne) ?_⟩
  have : H A k = H A k' := by
    have h0' : H A (k - k') = 0 := h0
    rw [H_sub, sub_eq_zero] at h0'; exact h0'
  simp [H_add, H_zero, this]

/-- **Teorema principal no reticulado.** Para provedor honesto:
`dist₁ (real) (ideal) ≤ 2·Pr[Bad] + n·L·M·2/(2B+1)`, e todo evento ruim é uma
solução SIS (`lattice_bad_SIS`). -/
theorem lattice_close_ideal (A : Matrix (Fin n) (Fin L) (ZMod q)) (B M : ℕ)
    {AssetId : Type} [DecidableEq AssetId] (catalog : AssetId → (Fin n → ZMod q))
    (corr : Corruption) (hP : corr .provider = false)
    (Z : Env (PDPrL.Input (Vec L) (Fin n → ZMod q) AssetId) (EOut (Vec L) (Fin n → ZMod q) AssetId))
    (t : ℕ) :
    dist₁ (output (real (latticeScheme A B M) catalog corr) Z t)
        (output (ideal (latticeScheme A B M) catalog corr) Z t) ≤
      2 * pBad (real (latticeScheme A B M) catalog corr) (Bad (latticeScheme A B M) catalog corr)
          Z t {} Z.init +
        t * ((L * M : ℕ) * (2 * ((2 * B + 1 : ℕ) : ENNReal)⁻¹)) :=
  real_close_ideal _ catalog corr (lattice_good A B M) hP Z t

end DrmFormal.PQ
