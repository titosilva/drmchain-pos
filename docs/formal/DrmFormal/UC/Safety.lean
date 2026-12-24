import DrmFormal.UC.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Transferência de propriedades de segurança (safety)

Uma **propriedade de segurança sobre as saídas** é um predicado `Bad` sobre a lista
de saídas de uma ativação, que nunca deve ser satisfeito. `SafeOut M Bad` diz que,
em todo estado alcançável de `M` (com probabilidade positiva) e para toda
entrada, nenhuma ativação produz saídas `Bad`.

**Teorema (`safe_transfer`).** Se `π` emula `φ` e `φ` é seguro para `Bad`, então
`π` também é. A prova constrói, para um contraexemplo hipotético em `π`, um
ambiente que reproduz a sequência de entradas e aposta `1` ao ver `Bad`. Esse
ambiente ganharia com probabilidade positiva no mundo real e nunca no ideal, o que
contradiz a emulação.

É isso que formaliza "as garantias da funcionalidade ideal valem no protocolo real".
-/

namespace DrmFormal.UC

open PMF Classical

variable {I O : Type}

/-- Estados alcançáveis com probabilidade positiva. -/
inductive MReach (M : Machine I O) : M.St → Prop
  | init : MReach M M.init
  | step {s : M.St} (i : I) (so : M.St × List O) :
      MReach M s → so ∈ (M.step s i).support → MReach M so.1

/-- Caminho com probabilidade positiva de `s` a `s'` pelas entradas `L`. -/
inductive Path (M : Machine I O) : M.St → List I → M.St → Prop
  | nil (s : M.St) : Path M s [] s
  | cons {s s' : M.St} (i : I) (L : List I) (so : M.St × List O) :
      so ∈ (M.step s i).support → Path M so.1 L s' → Path M s (i :: L) s'

theorem Path.snoc {M : Machine I O} {s s' : M.St} {L : List I} (h : Path M s L s')
    (i : I) (so : M.St × List O) (hso : so ∈ (M.step s' i).support) :
    Path M s (L ++ [i]) so.1 := by
  induction h with
  | nil s => exact .cons i [] so hso (.nil _)
  | cons j L so' hso' _ ih => exact .cons j _ so' hso' (ih hso)

theorem MReach.path {M : Machine I O} {s : M.St} (h : MReach M s) : ∃ L, Path M M.init L s := by
  induction h with
  | init => exact ⟨[], .nil _⟩
  | step i so _ hso ih =>
    obtain ⟨L, hL⟩ := ih
    exact ⟨L ++ [i], hL.snoc i so hso⟩

/-- Nenhuma ativação, a partir de um estado alcançável, produz saídas `Bad`. -/
def SafeOut (M : Machine I O) (Bad : List O → Prop) : Prop :=
  ∀ s, MReach M s → ∀ i, ∀ so ∈ (M.step s i).support, ¬ Bad so.2

/-- Ambiente que injeta uma lista fixa de entradas (repetindo `d` ao fim) e aposta
`1` se alguma ativação produzir saídas `Bad`. -/
noncomputable def flagEnv (Bad : List O → Prop) (d : I) (L : List I) : Env I O where
  St      := List I × Bool
  init    := (L, false)
  next    := fun z => match z.1 with
    | [] => PMF.pure (d, ([], z.2))
    | i :: is => PMF.pure (i, (is, z.2))
  observe := fun z os => (z.1, z.2 || decide (Bad os))
  guess   := fun z => z.2

/-- Lado real: um contraexemplo alcançável é visto pelo ambiente com probabilidade
positiva. -/
theorem flag_wins (M : Machine I O) (Bad : List O → Prop) (d : I) (i : I) (L₀ : List I) :
    ∀ (L : List I) (s s' : M.St) (b : Bool), Path M s L s' →
      ∀ so ∈ (M.step s' i).support, Bad so.2 →
      ∀ rest, true ∈ (exec M (flagEnv Bad d L₀) (L.length + 1) s
        (L ++ i :: rest, b)).support := by
  intro L
  induction L with
  | nil =>
    intro s s' b hp so hso hb rest
    cases hp
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨(i, (rest, b)), (PMF.mem_support_pure_iff _ _).mpr rfl, ?_⟩
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨so, hso, ?_⟩
    simp [exec, flagEnv, hb]
  | cons j L ih =>
    intro s s' b hp so hso hb rest
    cases hp with
    | cons _ _ so1 hso1 hp' =>
      refine (PMF.mem_support_bind_iff _ _ _).mpr
        ⟨(j, (L ++ i :: rest, b)), (PMF.mem_support_pure_iff _ _).mpr rfl, ?_⟩
      refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨so1, hso1, ?_⟩
      exact ih so1.1 s' _ hp' so hso hb rest

/-- Lado ideal: se `φ` é seguro, o ambiente nunca ganha. -/
theorem flag_never (M : Machine I O) (Bad : List O → Prop) (hM : SafeOut M Bad)
    (d : I) (L₀ : List I) :
    ∀ n (s : M.St) (L : List I), MReach M s →
      true ∉ (exec M (flagEnv Bad d L₀) n s (L, false)).support := by
  intro n
  induction n with
  | zero => intro s L _; simp [exec, flagEnv]
  | succ n ih =>
    intro s L hs hmem
    simp only [exec] at hmem
    obtain ⟨iz, hiz, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    obtain ⟨so, hso, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    have hb := hM s hs iz.1 so hso
    have hz : iz.2.2 = false := by
      rcases L with _ | ⟨l, L⟩ <;>
        · simp only [flagEnv, PMF.support_pure, Set.mem_singleton_iff] at hiz
          subst hiz; rfl
    have hobs : (flagEnv Bad d L₀).observe iz.2 so.2 = (iz.2.1, false) := by
      simp [flagEnv, hz, hb]
    rw [hobs] at hmem
    exact ih so.1 iz.2.1 (.step iz.1 so hs hso) hmem

/-- **Transferência de segurança**: propriedades de segurança sobre as saídas passam
do mundo ideal para o real. -/
theorem safe_transfer {π φ : Machine I O} (h : Emulates π φ) (Bad : List O → Prop)
    (hφ : SafeOut φ Bad) : SafeOut π Bad := by
  intro s hs i so hso hb
  obtain ⟨L, hL⟩ := hs.path
  have hr := flag_wins π Bad i i (L ++ [i]) L π.init s false hL so hso hb []
  have heq := h (flagEnv Bad i (L ++ [i])) (L.length + 1)
  simp only [output] at heq
  have hinit : (flagEnv Bad i (L ++ [i])).init = (L ++ [i], false) := rfl
  rw [hinit] at heq
  rw [heq] at hr
  exact flag_never φ Bad hφ i _ _ φ.init _ .init hr

end DrmFormal.UC
