import DrmFormal.PQ.Lattice
import DrmFormal.PQ.PDPrLProof

/-!
# Instância em reticulados (Ajtai/SIS)

`H(x) = A·x mod q`, chaves uniformes na caixa `[-B, B]^L`, conteúdo com `‖m‖∞ ≤ M`.

* `lattice_good`: as hipóteses do esquema valem com `δ = L·M·2/(2B+1)`.
* `lattice_bad_SIS`: o evento ruim, num estado alcançável, entrega uma solução SIS
  de norma `2M + 2B` para `A` (catálogo gerado honestamente).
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

/-- **Evento ruim ⇒ SIS.** Com catálogo gerado honestamente (cada `H_a` tem uma
pré-imagem de norma `≤ M`), o evento ruim, num estado alcançável, entrega uma solução
SIS de norma `2M + 2B` para `A`. -/
theorem lattice_bad_SIS (A : Matrix (Fin n) (Fin L) (ZMod q)) (B M : ℕ)
    {AssetId : Type} [DecidableEq AssetId] (catalog : AssetId → (Fin n → ZMod q))
    (hcat : ∀ a, ∃ m, Short M m ∧ H A m = catalog a)
    (corr : Corruption) (s : RSt (Vec L) (Fin n → ZMod q) AssetId)
    (hs : PDPrL.Inv (latticeScheme A B M) catalog corr s) (i : PDPrL.Input (Vec L) (Fin n → ZMod q) AssetId)
    (hb : PDPrL.Bad (latticeScheme A B M) catalog corr s i) :
    ∃ v, SISsol A (2 * M + 2 * B) v := by
  have hcat' : ∀ a, ∃ m, (latticeScheme A B M).okM m = true ∧ (latticeScheme A B M).H m = catalog a := by
    intro a; obtain ⟨m, h1, h2⟩ := hcat a
    exact ⟨m, by simpa [latticeScheme] using h1, h2⟩
  obtain ⟨v, hv, h0, hsh⟩ := bad_kernel _ catalog corr hcat' s hs i hb
  refine ⟨v, hv, ?_, h0⟩
  rcases hsh with ⟨k, k', rfl, hk, hk'⟩ | ⟨c, k, m, rfl, hc, hk, hm⟩
  · simp only [latticeScheme, decide_eq_true_eq] at hk hk'
    intro i
    have := abs_sub (k i) (k' i)
    have h1 := hk i; have h2 := hk' i
    simp only [Pi.sub_apply]; push_cast; linarith
  · simp only [latticeScheme, decide_eq_true_eq] at hc hk hm
    intro i
    have e1 := abs_sub (c i - k i) (m i)
    have e2 := abs_sub (c i) (k i)
    have h1 := hc i; have h2 := hk i; have h3 := hm i
    push_cast at h1
    simp only [Pi.sub_apply]; push_cast; linarith

/-- **Teorema principal no reticulado**, para todo padrão de corrupção:
`dist₁ (real) (ideal) ≤ 2·Pr[Bad] + n·L·M·2/(2B+1)`, e todo evento ruim é uma
solução SIS (`lattice_bad_SIS`). -/
theorem lattice_close_ideal (A : Matrix (Fin n) (Fin L) (ZMod q)) (B M : ℕ)
    {AssetId : Type} [DecidableEq AssetId] (catalog : AssetId → (Fin n → ZMod q))
    (corr : Corruption)
    (Z : Env (PDPrL.Input (Vec L) (Fin n → ZMod q) AssetId) (EOut (Vec L) (Fin n → ZMod q) AssetId))
    (t : ℕ) :
    dist₁ (output (real (latticeScheme A B M) catalog corr) Z t)
        (output (ideal (latticeScheme A B M) catalog corr) Z t) ≤
      2 * pBad (real (latticeScheme A B M) catalog corr) (Bad (latticeScheme A B M) catalog corr)
          Z t {} Z.init +
        t * ((L * M : ℕ) * (2 * ((2 * B + 1 : ℕ) : ENNReal)⁻¹)) :=
  real_close_ideal _ catalog corr (lattice_good A B M) Z t

end DrmFormal.PQ
