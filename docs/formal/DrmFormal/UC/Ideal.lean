import DrmFormal.UC.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Mundo ideal: funcionalidade + simulador

O ambiente usa **a mesma interface** nos dois mundos:

* `EIn.party p x`: entrada para a parte `p`. Se `p` estiver corrompida, a entrada
  é ignorada, porque o ambiente controla partes corrompidas pela interface do
  adversário;
* `EIn.adv a`: comando para o adversário (dummy) no vocabulário do protocolo real.

No mundo ideal:

1. uma entrada de parte honesta vai direto para a funcionalidade `F`;
2. um comando de adversário vai para o simulador `S`, que responde ao ambiente e
   pode enviar entradas para `F` (pela interface de adversário de `F` ou em nome
   de partes corrompidas);
3. cada saída de `F` é **roteada**: saídas para partes honestas vão ao ambiente;
   as demais (vazamentos, saídas para partes corrompidas, avisos públicos) vão para
   `S`, que as traduz em saídas para o ambiente.

Três restrições valem por construção:
* `S` não vê o estado de `F`, só o que `F` lhe envia: `Simulator` não recebe
  nenhum argumento do tipo de estado de `F`;
* `S` não produz saídas de partes honestas: as suas saídas têm tipo `AOut`;
* `S` só aciona `F` pela interface do adversário ou em nome de partes corrompidas:
  as entradas que `S` gera passam pelo filtro `simOk`.
-/

namespace DrmFormal.UC

/-- Funcionalidade determinística. -/
structure Functionality (FIn FOut : Type) where
  St   : Type
  init : St
  step : St → FIn → St × List FOut

/-- Simulador probabilístico. As suas saídas têm o tipo `AOut` (visão do adversário e
dados públicos), que é injetado nas saídas do ambiente. Assim, **o simulador não
consegue produzir saídas de partes honestas**: essas só vêm da funcionalidade. -/
structure Simulator (EAdv FIn FLeak AOut : Type) where
  St     : Type
  init   : St
  onAdv  : St → EAdv → PMF (St × List AOut × List FIn)
  onLeak : St → FLeak → PMF (St × List AOut)

inductive EIn (Party PIn EAdv : Type)
  | party (p : Party) (x : PIn)
  | adv   (a : EAdv)

variable {Party PIn EAdv FIn FOut FLeak AOut EOut : Type}

/-- Executa `F` sobre uma lista de entradas. -/
def runF (F : Functionality FIn FOut) : F.St → List FIn → F.St × List FOut
  | s, [] => (s, [])
  | s, i :: is =>
      let r₁ := F.step s i
      let r₂ := runF F r₁.1 is
      (r₂.1, r₁.2 ++ r₂.2)

/-- Trata as saídas de `F`, entregando ao simulador o que é dele. -/
noncomputable def handle (S : Simulator EAdv FIn FLeak AOut) (injA : AOut → EOut)
    (route : FOut → EOut ⊕ FLeak) :
    S.St → List FOut → PMF (S.St × List EOut)
  | s, [] => PMF.pure (s, [])
  | s, o :: os =>
      match route o with
      | .inl e => (handle S injA route s os).map fun r => (r.1, e :: r.2)
      | .inr l => (S.onLeak s l).bind fun r =>
          (handle S injA route r.1 os).map fun r' => (r'.1, r.2.map injA ++ r'.2)

/-- O mundo ideal como máquina. -/
noncomputable def idealWorld (F : Functionality FIn FOut) (S : Simulator EAdv FIn FLeak AOut)
    (injA : AOut → EOut) (route : FOut → EOut ⊕ FLeak) (toF : Party → PIn → FIn)
    (simOk : FIn → Bool) (corr : Party → Bool) :
    Machine (EIn Party PIn EAdv) EOut where
  St   := F.St × S.St
  init := (F.init, S.init)
  step := fun st i =>
    match i with
    | .party p x =>
        if corr p then PMF.pure (st, [])
        else
          let r := F.step st.1 (toF p x)
          (handle S injA route st.2 r.2).map fun h => ((r.1, h.1), h.2)
    | .adv a =>
        (S.onAdv st.2 a).bind fun r =>
          let rf := runF F st.1 (r.2.2.filter simOk)
          (handle S injA route r.1 rf.2).map fun h => ((rf.1, h.1), r.2.1.map injA ++ h.2)

end DrmFormal.UC
