import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Homomorphic Hiding em `ZMod q` (versão com Mathlib)

Versão do protocolo corrigida no artigo: chaves uniformes em `ℤ_q` e
`HH(x) = g^x` com `g` de ordem `q` num grupo qualquer `G`.

Ao contrário de `DrmFormal.HomHash` (que modela em `ℤ` os erros do protótipo),
aqui o grupo é genérico e a aritmética já é `mod q` por construção. Isso permite
enunciar o sigilo perfeito como igualdade de distribuições (`PMF`).
-/

namespace DrmFormal.ZModHH

variable {G : Type*} [Group G] {q : ℕ} [NeZero q]

/-- Distribuição uniforme sobre um tipo finito não vazio. Definida aqui porque o
Mathlib desta versão moveu as uniformes de `PMF` para `Measure`. -/
noncomputable def unif (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

theorem unif_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    unif α a = (Fintype.card α : ENNReal)⁻¹ := rfl

/-- `HH(x) = g^x`, com `x ∈ ℤ_q`. -/
def HH (g : G) (x : ZMod q) : G := g ^ x.val

variable (g : G) (hg : orderOf g = q)
include hg

/-- `HH` é homomorfismo `(ℤ_q, +) → (G, ·)`. -/
theorem HH_add (x y : ZMod q) : HH g (x + y) = HH g x * HH g y := by
  unfold HH
  rw [← pow_add, ZMod.val_add]
  have h := pow_mod_orderOf g (x.val + y.val)
  rw [hg] at h
  exact h

/-- `HH` é injetiva, pois `g` tem ordem exatamente `q`. -/
theorem HH_injective : Function.Injective (HH (q := q) g) := by
  intro x y h
  unfold HH at h
  rw [pow_eq_pow_iff_modEq, hg] at h
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  exact ZMod.val_injective q (Nat.ModEq.eq_of_lt_of_lt h hx hy)

/-- Verificação do mediador: `HH(c) = HH(F) · HH(k)`. -/
def check (hc hF hk : G) : Prop := hc = hF * hk

/-- Completude. -/
theorem completeness (F k : ZMod q) : check (HH g (F + k)) (HH g F) (HH g k) :=
  HH_add g hg F k

/-- Correção exata: em `ℤ_q` não existe ataque de wrap-around. Se a verificação
passa, `c − k = F`. -/
theorem soundness (c F k : ZMod q) (h : check (HH g c) (HH g F) (HH g k)) :
    c - k = F := by
  unfold check at h
  rw [← HH_add g hg] at h
  have := HH_injective g hg h
  rw [this]; ring

omit hg in
/-- **Sigilo perfeito**: com `k` uniforme, o texto cifrado `F + k` é uniforme
para qualquer `F`, ou seja, não depende de `F`. -/
theorem otp_perfect (F : ZMod q) :
    (unif (ZMod q)).map (fun k => F + k) = unif (ZMod q) := by
  ext c
  rw [PMF.map_apply, unif_apply]
  classical
  have : ∀ k : ZMod q, (if c = F + k then (unif (ZMod q)) k else 0)
      = if k = c - F then (Fintype.card (ZMod q) : ENNReal)⁻¹ else 0 := by
    intro k
    rw [unif_apply]
    have e : (c = F + k) ↔ (k = c - F) := by
      rw [eq_sub_iff_add_eq, add_comm, eq_comm]
    simp only [e]
  convert (tsum_congr this).trans (tsum_ite_eq _ _)

omit hg in
/-- **Simulador para o mediador honesto-mas-curioso**: a visão real do mediador,
`(HH(c), k)` com `c = F + k`, tem a mesma distribuição que a do simulador, que só
usa o valor público `HH(F)`. É o argumento de zero-knowledge do artigo, agora como
igualdade de distribuições. -/
noncomputable def mediatorView (F : ZMod q) : PMF (G × ZMod q) :=
  (unif (ZMod q)).map (fun k => (HH g (F + k), k))

omit hg in
noncomputable def mediatorSim (tagF : G) : PMF (G × ZMod q) :=
  (unif (ZMod q)).map (fun k => (tagF * HH g k, k))

theorem mediator_view_simulatable (F : ZMod q) :
    mediatorView g F = mediatorSim g (HH g F) := by
  unfold mediatorView mediatorSim
  congr 1
  funext k
  rw [HH_add g hg]

end DrmFormal.ZModHH
