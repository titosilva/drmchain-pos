import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Esqueleto de um framework estilo SUC (Simplified UC)

Escolhas de modelagem (versão inicial):

* **Máquinas reativas probabilísticas**: cada ativação recebe uma entrada e
  devolve, com uma distribuição (`PMF`), o novo estado e uma lista de saídas.
* **Adversário dummy**: o ambiente fala diretamente com a interface do
  adversário. Pelo resultado clássico do UC, isso é equivalente a quantificar
  sobre todos os adversários, e simplifica a definição de emulação.
* **Corrupção estática**: o conjunto de partes corrompidas é um parâmetro.
* **Segurança perfeita**: emulação é *igualdade* das distribuições do bit de
  saída do ambiente, para todo ambiente e todo número de ativações. Segurança
  computacional (com limites concretos) fica para depois.

O mundo ideal (funcionalidade + simulador) está em `UC/Ideal.lean`, o critério de
emulação por mapa de estados em `UC/Emulation.lean` e a prova para o PDPr-HH em
`UC/PDPrHH*.lean`. O teorema de composição ainda não foi formalizado.
-/

namespace DrmFormal.UC

/-- Máquina reativa probabilística com entradas `I` e saídas `O`. -/
structure Machine (I O : Type) where
  St   : Type
  init : St
  step : St → I → PMF (St × List O)

/-- Máquina determinística vista como probabilística. -/
noncomputable def Machine.ofDet {I O S : Type} (init : S) (f : S → I → S × List O) :
    Machine I O :=
  ⟨S, init, fun s i => PMF.pure (f s i)⟩

/-- Ambiente: escolhe a próxima entrada (com aleatoriedade), observa as saídas
e, ao final, produz um bit de palpite. -/
structure Env (I O : Type) where
  St      : Type
  init    : St
  next    : St → PMF (I × St)
  observe : St → List O → St
  guess   : St → Bool

/-- Execução de `n` ativações de `M` contra o ambiente `Z`. -/
noncomputable def exec {I O : Type} (M : Machine I O) (Z : Env I O) :
    ℕ → M.St → Z.St → PMF Bool
  | 0, _, z => PMF.pure (Z.guess z)
  | n + 1, s, z =>
      (Z.next z).bind fun iz =>
        (M.step s iz.1).bind fun so =>
          exec M Z n so.1 (Z.observe iz.2 so.2)

/-- Distribuição do bit de saída do ambiente. -/
noncomputable def output {I O : Type} (M : Machine I O) (Z : Env I O) (n : ℕ) : PMF Bool :=
  exec M Z n M.init Z.init

/-- **Emulação perfeita**: nenhum ambiente distingue `π` de `φ`. -/
def Emulates {I O : Type} (π φ : Machine I O) : Prop :=
  ∀ (Z : Env I O) (n : ℕ), output π Z n = output φ Z n

theorem Emulates.refl {I O : Type} (π : Machine I O) : Emulates π π := fun _ _ => rfl

theorem Emulates.trans {I O : Type} {π φ ψ : Machine I O}
    (h₁ : Emulates π φ) (h₂ : Emulates φ ψ) : Emulates π ψ :=
  fun Z n => (h₁ Z n).trans (h₂ Z n)

/-- Fecho reflexivo-transitivo das transições de uma máquina determinística,
usado para enunciar invariantes. -/
inductive Reach {I O S : Type} (f : S → I → S × List O) (init : S) : S → Prop
  | init : Reach f init init
  | step {s : S} (i : I) : Reach f init s → Reach f init (f s i).1

end DrmFormal.UC
