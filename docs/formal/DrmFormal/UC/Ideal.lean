import DrmFormal.UC.Basic
import DrmFormal.UC.Safety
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

namespace DrmFormal.UC

variable {Party PIn EAdv FIn FOut FLeak AOut EOut : Type}

/-- Toda saída de `handle` ou é roteada de uma saída de `F`, ou é uma saída do
simulador injetada. -/
theorem handle_out (S : Simulator EAdv FIn FLeak AOut) (injA : AOut → EOut)
    (route : FOut → EOut ⊕ FLeak) (os : List FOut) :
    ∀ (s : S.St), ∀ r ∈ (handle S injA route s os).support, ∀ e ∈ r.2,
      (∃ o ∈ os, route o = .inl e) ∨ ∃ x, e = injA x := by
  induction os with
  | nil => intro s r hr e he; simp [handle] at hr; subst hr; simp at he
  | cons o os ih =>
    intro s r hr e he
    simp only [handle] at hr
    split at hr
    next e0 h0 =>
      simp only [PMF.support_map, Set.mem_image] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact .inl ⟨o, by simp, h0⟩
      · rcases ih s r' hr' e he with ⟨o', ho', h'⟩ | h
        · exact .inl ⟨o', by simp [ho'], h'⟩
        · exact .inr h
    next l h0 =>
      simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hr
      obtain ⟨r1, -, r', hr', rfl⟩ := hr
      simp only [List.mem_append, List.mem_map] at he
      rcases he with ⟨x, -, rfl⟩ | he
      · exact .inr ⟨x, rfl⟩
      · rcases ih r1.1 r' hr' e he with ⟨o', ho', h'⟩ | h
        · exact .inl ⟨o', by simp [ho'], h'⟩
        · exact .inr h

end DrmFormal.UC

namespace DrmFormal.UC

variable {Party PIn EAdv FIn FOut FLeak AOut EOut : Type}

/-- Toda saída de `runF` vem de um passo de `F` num estado alcançável. -/
theorem runF_out (F : Functionality FIn FOut) (is : List FIn) :
    ∀ s, Reach F.step F.init s →
      Reach F.step F.init (runF F s is).1 ∧
      ∀ o ∈ (runF F s is).2, ∃ fs fi, Reach F.step F.init fs ∧ o ∈ (F.step fs fi).2 := by
  induction is with
  | nil => intro s hs; exact ⟨hs, by simp [runF]⟩
  | cons i is ih =>
    intro s hs
    obtain ⟨h1, h2⟩ := ih (F.step s i).1 (.step i hs)
    refine ⟨h1, ?_⟩
    intro o ho
    change o ∈ (F.step s i).2 ++ (runF F (F.step s i).1 is).2 at ho
    rcases List.mem_append.mp ho with ho | ho
    · exact ⟨s, i, hs, ho⟩
    · exact h2 o ho

/-- Nos estados alcançáveis do mundo ideal, o estado de `F` é alcançável por `F`, e
toda saída do mundo ideal ou é uma saída do simulador injetada, ou é roteada de uma
saída de `F` produzida num estado alcançável de `F`. -/
theorem ideal_out_source (F : Functionality FIn FOut) (S : Simulator EAdv FIn FLeak AOut)
    (injA : AOut → EOut) (route : FOut → EOut ⊕ FLeak) (toF : Party → PIn → FIn)
    (simOk : FIn → Bool) (corr : Party → Bool)
    (st : F.St × S.St) (hst : Reach F.step F.init st.1) (i : EIn Party PIn EAdv) :
    ∀ so ∈ ((idealWorld F S injA route toF simOk corr).step st i).support,
      Reach F.step F.init so.1.1 ∧
      ∀ e ∈ so.2, (∃ x, e = injA x) ∨
        ∃ fs fi o, Reach F.step F.init fs ∧ o ∈ (F.step fs fi).2 ∧ route o = .inl e := by
  intro so hso
  rcases i with ⟨p, x⟩ | a
  · simp only [idealWorld] at hso
    split_ifs at hso
    · rw [(PMF.mem_support_pure_iff _ _).mp hso]; exact ⟨hst, by simp⟩
    · obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hso
      refine ⟨.step _ hst, ?_⟩
      intro e he
      rcases handle_out S injA route _ st.2 r hr e he with ⟨o, ho, hro⟩ | h
      · exact .inr ⟨st.1, toF p x, o, hst, ho, hro⟩
      · exact .inl h
  · obtain ⟨r, -, hr2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hso
    obtain ⟨h, hh, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr2
    obtain ⟨c1, c2⟩ := runF_out F (r.2.2.filter simOk) st.1 hst
    refine ⟨c1, ?_⟩
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp he
      exact .inl ⟨x, rfl⟩
    · rcases handle_out S injA route _ r.1 h hh e he with ⟨o, ho, hro⟩ | hx
      · obtain ⟨fs, fi, hfs, hfo⟩ := c2 o ho
        exact .inr ⟨fs, fi, o, hfs, hfo, hro⟩
      · exact .inl hx

/-- O estado de `F` em todo estado alcançável do mundo ideal é alcançável por `F`. -/
theorem ideal_reach (F : Functionality FIn FOut) (S : Simulator EAdv FIn FLeak AOut)
    (injA : AOut → EOut) (route : FOut → EOut ⊕ FLeak) (toF : Party → PIn → FIn)
    (simOk : FIn → Bool) (corr : Party → Bool)
    (st : (idealWorld F S injA route toF simOk corr).St)
    (h : MReach (idealWorld F S injA route toF simOk corr) st) :
    Reach F.step F.init (st : F.St × S.St).1 := by
  induction h with
  | init => exact .init
  | step i so _ hso ih => exact (ideal_out_source F S injA route toF simOk corr _ ih i so hso).1

end DrmFormal.UC
