import DrmFormal.UC.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Emulação preserva a visão inteira do ambiente

`Emulates` compara só o bit final do ambiente. Como o ambiente é arbitrário (estado
de qualquer tipo, sem limite computacional), isso equivale a comparar a
**distribuição do estado final do ambiente**, isto é, toda a sua visão: entradas
escolhidas, saídas observadas e escolhas aleatórias.

`view_eq`: se `π` emula `φ`, a distribuição do estado final de qualquer ambiente é a
mesma nos dois mundos, para todo número de ativações.
-/

namespace DrmFormal.UC

open PMF Classical

variable {I O : Type}

/-- Distribuição do estado final do ambiente após `n` ativações. -/
noncomputable def view (M : Machine I O) (Z : Env I O) : ℕ → M.St → Z.St → PMF Z.St
  | 0, _, z => PMF.pure z
  | n + 1, s, z =>
      (Z.next z).bind fun iz =>
        (M.step s iz.1).bind fun so =>
          view M Z n so.1 (Z.observe iz.2 so.2)

/-- O mesmo ambiente com outro palpite final. -/
def Env.withGuess (Z : Env I O) (gs : Z.St → Bool) : Env I O where
  St := Z.St
  init := Z.init
  next := Z.next
  observe := Z.observe
  guess := gs

theorem exec_eq_view_map (M : Machine I O) (Z : Env I O) (gs : Z.St → Bool) :
    ∀ n s z, exec M (Z.withGuess gs) n s z = PMF.map gs (view M Z n s z) := by
  intro n
  induction n with
  | zero => intro s z; exact (PMF.pure_map (f := gs) (a := z)).symm
  | succ n ih =>
    intro s z
    simp only [exec, view, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun iz => ?_)
    refine congrArg (PMF.bind _) (funext fun so => ?_)
    exact ih _ _

/-- **A emulação perfeita preserva a visão inteira do ambiente.** -/
theorem view_eq {π φ : Machine I O} (h : Emulates π φ) (Z : Env I O) (n : ℕ) :
    view π Z n π.init Z.init = view φ Z n φ.init Z.init := by
  ext x
  have hx := h (Z.withGuess fun z => decide (z = x)) n
  simp only [output] at hx
  have e1 := exec_eq_view_map π Z (fun z => decide (z = x)) n π.init Z.init
  have e2 := exec_eq_view_map φ Z (fun z => decide (z = x)) n φ.init Z.init
  have hinit : (Z.withGuess fun z => decide (z = x)).init = Z.init := rfl
  rw [hinit] at hx
  rw [e1, e2] at hx
  have key : ∀ p : PMF Z.St, (PMF.map (fun z => decide (z = x)) p) true = p x := by
    intro p
    rw [PMF.map_apply]
    rw [tsum_eq_single x]
    · simp
    · intro b hb; simp [hb]
  rw [← key, ← key, hx]

end DrmFormal.UC
