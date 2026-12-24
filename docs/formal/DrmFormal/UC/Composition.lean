import DrmFormal.UC.Emulation

/-!
# Composição: trocar uma sub-rotina por outra que a emula

Um **contexto** `C` é um protocolo de nível superior que usa uma sub-rotina com
entradas `SI` e saídas `SO`. Por exemplo, a camada de pagamentos do DRMChain usa
`F_PDPr` como sub-rotina. A cada ativação externa, `C`:
1. processa a entrada (`pre`): produz saídas externas e uma lista de chamadas à
   sub-rotina;
2. para cada chamada, em ordem, ativa a sub-rotina e processa as saídas dela
   (`post`), produzindo mais saídas externas.

`compose C M` é a máquina resultante. Toda a interação com a sub-rotina passa por
`C`, inclusive a interface do adversário. Isso não perde generalidade com o
adversário dummy, pois `C` pode repassar comandos e vazamentos.

**Teorema (`emulates_compose`).** Se `π` emula `φ` e `C` faz no máximo `B` chamadas
por ativação, então `compose C π` emula `compose C φ`.

A prova é a clássica: o ambiente `Z` e o contexto `C` juntos formam um novo
ambiente `Z'` para a sub-rotina (`absorb`). O número de ativações da sub-rotina
difere do número de ativações externas, e a cota `B` garante que `n·B + 1`
ativações bastam. Depois disso, `Z'` fica congelado.
-/

namespace DrmFormal.UC

open PMF Classical

/-- Contexto (protocolo de nível superior) sobre uma sub-rotina `SI → SO`. -/
structure Context (I O SI SO : Type) where
  St   : Type
  init : St
  pre  : St → I → PMF (St × List O × List SI)
  post : St → List SO → PMF (St × List O)

variable {I O SI SO : Type}

/-- Executa uma lista de chamadas à sub-rotina, processando cada resposta. -/
noncomputable def runCalls (C : Context I O SI SO) (M : Machine SI SO) :
    C.St → M.St → List SI → PMF (C.St × M.St × List O)
  | c, s, [] => PMF.pure (c, s, [])
  | c, s, x :: xs =>
      (M.step s x).bind fun so =>
        (C.post c so.2).bind fun co =>
          (runCalls C M co.1 so.1 xs).bind fun r => PMF.pure (r.1, r.2.1, co.2 ++ r.2.2)

/-- O protocolo composto. -/
noncomputable def compose (C : Context I O SI SO) (M : Machine SI SO) : Machine I O where
  St   := C.St × M.St
  init := (C.init, M.init)
  step := fun cs i =>
    (C.pre cs.1 i).bind fun r =>
      (runCalls C M r.1 cs.2 r.2.2).bind fun t => PMF.pure ((t.1, t.2.1), r.2.1 ++ t.2.2)

/-! ## O ambiente absorvido -/

/-- Estado do ambiente `Z'`: estado de `Z` e de `C`, ativações externas restantes,
chamadas pendentes, saídas acumuladas da ativação em curso, e a última resposta da
sub-rotina ainda não processada. -/
structure AbsSt (ZS CS SI O SO : Type) where
  z    : ZS
  c    : CS
  b    : ℕ
  q    : List SI
  acc  : Option (List O)
  pend : Option (List SO)

variable (Z : Env I O) (C : Context I O SI SO)

def obsOpt (z : Z.St) : Option (List O) → Z.St
  | none => z
  | some a => Z.observe z a

noncomputable def pendStep (c : C.St) : Option (List SO) → PMF (C.St × List O)
  | none => PMF.pure (c, [])
  | some so => C.post c so

variable [Inhabited SI]

/-- Começa ativações externas até encontrar uma que chame a sub-rotina. -/
noncomputable def absLoop : ℕ → Z.St → C.St → PMF (SI × AbsSt Z.St C.St SI O SO)
  | 0, z, c => PMF.pure (default, ⟨z, c, 0, [], none, none⟩)
  | b + 1, z, c =>
      (Z.next z).bind fun iz =>
        (C.pre c iz.1).bind fun r =>
          match r.2.2 with
          | [] => absLoop b (Z.observe iz.2 r.2.1) r.1
          | x :: xs => PMF.pure (x, ⟨iz.2, r.1, b, xs, some r.2.1, none⟩)

noncomputable def absNext (st : AbsSt Z.St C.St SI O SO) : PMF (SI × AbsSt Z.St C.St SI O SO) :=
  (pendStep C st.c st.pend).bind fun co =>
    match st.q with
    | x :: xs => PMF.pure (x, ⟨st.z, co.1, st.b, xs, st.acc.map (fun a => a ++ co.2), none⟩)
    | [] => absLoop Z C st.b (obsOpt Z st.z (st.acc.map (fun a => a ++ co.2))) co.1

/-- O ambiente `Z'` = `Z` + `C`, que interage diretamente com a sub-rotina. -/
noncomputable def absorb (n : ℕ) : Env SI SO where
  St      := AbsSt Z.St C.St SI O SO
  init    := ⟨Z.init, C.init, n, [], none, none⟩
  next    := absNext Z C
  observe := fun st so => ⟨st.z, st.c, st.b, st.q, st.acc, some so⟩
  guess   := fun st => Z.guess st.z

/-! ## A simulação -/

variable (M : Machine SI SO) (n : ℕ)

/-- O que resta da execução composta, a partir de um estado de `Z'`. -/
noncomputable def rest (st : AbsSt Z.St C.St SI O SO) (s : M.St) : PMF Bool :=
  (pendStep C st.c st.pend).bind fun co =>
    (runCalls C M co.1 s st.q).bind fun t =>
      exec (compose C M) Z st.b (t.1, t.2.1) (obsOpt Z st.z (st.acc.map (fun a => a ++ (co.2 ++ t.2.2))))

theorem exec_absorb_succ (N : ℕ) (s : M.St) (st : AbsSt Z.St C.St SI O SO) :
    exec M (absorb Z C n) (N + 1) s st =
      (absNext Z C st).bind fun xst => (M.step s xst.1).bind fun so =>
        exec M (absorb Z C n) N so.1 ⟨xst.2.z, xst.2.c, xst.2.b, xst.2.q, xst.2.acc, some so.2⟩ :=
  rfl

theorem frozen (N : ℕ) : ∀ (z : Z.St) (c : C.St) (pend : Option (List SO)) (s : M.St),
    exec M (absorb Z C n) N s ⟨z, c, 0, [], none, pend⟩ = PMF.pure (Z.guess z) := by
  induction N with
  | zero => intro z c pend s; rfl
  | succ N ih =>
    intro z c pend s
    rw [exec_absorb_succ]
    simp only [absNext, absLoop, obsOpt, Option.map_none, PMF.bind_bind, PMF.pure_bind]
    have : ∀ co : C.St × List O,
        ((M.step s default).bind fun so =>
          exec M (absorb Z C n) N so.1 ⟨z, co.1, 0, [], none, some so.2⟩) =
        PMF.pure (Z.guess z) := by
      intro co
      simp only [ih, PMF.bind_const]
    simp only [this, PMF.bind_const]

variable {B : ℕ}

/-- Com orçamento suficiente, `N` ativações de `Z'` reproduzem o resto da execução. -/
def Main (N : ℕ) : Prop :=
  ∀ (st : AbsSt Z.St C.St SI O SO) (s : M.St), st.q.length + st.b * B + 1 ≤ N →
    exec M (absorb Z C n) N s st = rest Z C M st s

/-- O laço que inicia ativações externas, seguido de `N` ativações. -/
def Loop (N : ℕ) : Prop :=
  ∀ (b : ℕ) (z : Z.St) (c : C.St) (s : M.St), b * B ≤ N →
    (absLoop Z C b z c).bind (fun xst =>
      (M.step s xst.1).bind fun so =>
        exec M (absorb Z C n) N so.1 ⟨xst.2.z, xst.2.c, xst.2.b, xst.2.q, xst.2.acc, some so.2⟩) =
    exec (compose C M) Z b (c, s) z

theorem loop_of_main (hB : ∀ c i, ∀ r ∈ (C.pre c i).support, r.2.2.length ≤ B) (N : ℕ)
    (hmain : Main Z C M n (B := B) N) : Loop Z C M n (B := B) N := by
  intro b
  induction b with
  | zero =>
    intro z c s _
    simp only [absLoop, PMF.pure_bind]
    simp only [frozen, PMF.bind_const]
    rfl
  | succ b ihb =>
    intro z c s hb
    simp only [absLoop, exec, compose, PMF.bind_bind]
    refine PMF.bind_congr_support _ _ _ fun iz _ => ?_
    refine PMF.bind_congr_support _ _ _ fun r hr => ?_
    have hl := hB c iz.1 r hr
    obtain ⟨c1, os1, calls⟩ := r
    have hb' : b * B + B ≤ N := by rw [Nat.succ_mul] at hb; exact hb
    cases calls with
    | nil =>
      simp only [runCalls, PMF.pure_bind, List.append_nil]
      exact ihb _ _ _ (by omega)
    | cons x xs =>
      simp only [List.length_cons] at hl
      simp only [runCalls, PMF.pure_bind, PMF.bind_bind]
      refine PMF.bind_congr_support _ _ _ fun so _ => ?_
      rw [hmain _ _ (by simp only; omega)]
      simp only [rest, pendStep, obsOpt, Option.map_some, PMF.pure_bind]
      rfl

theorem main_succ (N : ℕ) (hmain : Main Z C M n (B := B) N) (hloop : Loop Z C M n (B := B) N) :
    Main Z C M n (B := B) (N + 1) := by
  intro st s hst
  obtain ⟨z, c, b, q, acc, pend⟩ := st
  rw [exec_absorb_succ]
  simp only [rest, absNext, PMF.bind_bind]
  refine PMF.bind_congr_support _ _ _ fun co _ => ?_
  cases q with
  | nil =>
    simp only [List.length_nil] at hst
    simp only [runCalls, PMF.pure_bind, List.append_nil]
    exact hloop _ _ _ _ (by omega)
  | cons x xs =>
    simp only [List.length_cons] at hst
    simp only [runCalls, PMF.pure_bind, PMF.bind_bind]
    refine PMF.bind_congr_support _ _ _ fun so _ => ?_
    rw [hmain _ _ (by simp only; omega)]
    simp only [rest, pendStep, Option.map_map, Function.comp_def, List.append_assoc,
      PMF.bind_bind, PMF.pure_bind]

theorem main_all (hB : ∀ c i, ∀ r ∈ (C.pre c i).support, r.2.2.length ≤ B) :
    ∀ N, Main Z C M n (B := B) N := by
  intro N
  induction N with
  | zero => intro st s h; omega
  | succ N ih => exact main_succ Z C M n N ih (loop_of_main Z C M n hB N ih)

/-- A execução composta é a execução da sub-rotina contra o ambiente absorvido. -/
theorem output_compose (hB : ∀ c i, ∀ r ∈ (C.pre c i).support, r.2.2.length ≤ B) :
    output (compose C M) Z n = output M (absorb Z C n) (n * B + 1) := by
  have h := main_all Z C M n hB (n * B + 1) (absorb Z C n).init M.init (by simp [absorb])
  change exec (compose C M) Z n (C.init, M.init) Z.init =
    exec M (absorb Z C n) (n * B + 1) M.init (absorb Z C n).init
  rw [h]
  simp [rest, pendStep, runCalls, obsOpt, absorb]

/-- **Teorema de composição.** Trocar uma sub-rotina por outra que ela emula preserva a
emulação, para todo contexto com número limitado de chamadas por ativação. -/
theorem emulates_compose {π φ : Machine SI SO} (h : Emulates π φ) (C : Context I O SI SO)
    (B : ℕ) (hB : ∀ c i, ∀ r ∈ (C.pre c i).support, r.2.2.length ≤ B) :
    Emulates (compose C π) (compose C φ) := by
  intro Z n
  rw [output_compose Z C π n hB, output_compose Z C φ n hB]
  exact h _ _

end DrmFormal.UC
