import DrmFormal.UC.Composition
import DrmFormal.UC.Safety

/-!
# Ledger com atraso, ordem adversarial e leitores defasados

Modelo de ledger no espírito do `G_ledger` de Badertscher–Maurer–Tschudi–Zikas
(CRYPTO 2017), sem relógio:

* cada ativação do protocolo que publica algo gera uma **entrada** (a lista das saídas
  destinadas ao ledger), que fica **pendente**;
* o adversário escolhe **quando e em que ordem** as entradas pendentes entram na cadeia
  (`include n`);
* cada leitor `r` (parte ou público) tem um **ponteiro** próprio, que o adversário avança
  (`read r`): ao ler uma entrada, `r` recebe a sua parte dela. Leitores diferentes veem
  prefixos diferentes da cadeia;
* `sync` modela a garantia de *liveness* do ledger (no `G_ledger`, passado o atraso
  máximo, toda transação está incluída e todo leitor honesto a vê): inclui todas as
  pendentes e leva todos os leitores ao fim da cadeia.

Saídas com `rcpt o = none` (mensagens de rede, vistas pelo adversário) não passam pelo
ledger. O ledger é um **contexto** (`Composition`), então emular dentro dele é corolário
do teorema de composição (`emulates_ledger`).
-/

namespace DrmFormal.UC

set_option linter.unusedSectionVars false

/-- Comandos do ledger. -/
inductive LCmd (R : Type)
  | include (n : ℕ)
  | read (r : R)
  | sync

abbrev LIn (I R : Type) := I ⊕ LCmd R

structure LSt (O R : Type) where
  pending : List (List O)
  chain   : List (List O)
  ptr     : R → ℕ

variable {I O R : Type} [DecidableEq R]
variable (rcpt : O → Option R) (rs : List R)

/-- A parte de uma entrada destinada ao leitor `r`. -/
def part (r : R) (e : List O) : List O := e.filter fun o => rcpt o = some r

/-- A saída vai para o ledger. -/
def onLedger (o : O) : Bool := (rcpt o).isSome

/-- Efeito de um comando do ledger: novo estado e saídas entregues. -/
def lcmd (st : LSt O R) : LCmd R → LSt O R × List O
  | .include n =>
      if h : n < st.pending.length then
        ({ st with pending := st.pending.eraseIdx n, chain := st.chain ++ [st.pending[n]] }, [])
      else (st, [])
  | .read r =>
      if h : st.ptr r < st.chain.length then
        ({ st with ptr := Function.update st.ptr r (st.ptr r + 1) }, part rcpt r st.chain[st.ptr r])
      else (st, [])
  | .sync =>
      ({ pending := [], chain := st.chain ++ st.pending,
         ptr := fun r => if r ∈ rs then (st.chain ++ st.pending).length else st.ptr r },
       rs.flatMap fun r => ((st.chain ++ st.pending).drop (st.ptr r)).flatMap (part rcpt r))

/-- Registro das saídas de uma ativação do protocolo. -/
def lpostSt (st : LSt O R) (os : List O) : LSt O R :=
  if (os.filter (onLedger rcpt)).isEmpty then st
  else { st with pending := st.pending ++ [os.filter (onLedger rcpt)] }

noncomputable def lpre (st : LSt O R) : LIn I R → PMF (LSt O R × List O × List I)
  | .inl i => PMF.pure (st, [], [i])
  | .inr c => PMF.pure ((lcmd rcpt rs st c).1, (lcmd rcpt rs st c).2, [])

@[reducible] noncomputable def ledgerCtx : Context (LIn I R) O I O where
  St   := LSt O R
  init := ⟨[], [], fun _ => 0⟩
  pre  := lpre rcpt rs
  post := fun st os => PMF.pure (lpostSt rcpt st os, os.filter fun o => !onLedger rcpt o)

/-- O protocolo `π` publicando pelo ledger. -/
@[reducible] noncomputable def Machine.ledger (π : Machine I O) : Machine (LIn I R) O :=
  compose (ledgerCtx rcpt rs) π

variable {rcpt rs}

theorem mem_ledger_inl {π : Machine I O} {c : LSt O R} {s : π.St} {i : I}
    {so : (LSt O R × π.St) × List O}
    (h : so ∈ ((π.ledger rcpt rs).step (c, s) (.inl i)).support) :
    ∃ so' ∈ (π.step s i).support,
      so = ((lpostSt rcpt c so'.2, so'.1), so'.2.filter fun o => !onLedger rcpt o) := by
  simp only [Machine.ledger, compose, ledgerCtx, lpre, runCalls, PMF.pure_bind, PMF.bind_bind,
    List.nil_append, List.append_nil] at h
  have h := (PMF.mem_support_iff _ _).2 h
  rw [PMF.mem_support_bind_iff] at h
  obtain ⟨so', hso', h⟩ := h
  rw [PMF.mem_support_pure_iff] at h
  exact ⟨so', hso', by simpa using h⟩

theorem mem_ledger_inr {π : Machine I O} {c : LSt O R} {s : π.St} {cmd : LCmd R}
    {so : (LSt O R × π.St) × List O}
    (h : so ∈ ((π.ledger rcpt rs).step (c, s) (.inr cmd)).support) :
    so = (((lcmd rcpt rs c cmd).1, s), (lcmd rcpt rs c cmd).2) := by
  simp only [Machine.ledger, compose, ledgerCtx, lpre, runCalls, PMF.pure_bind,
    List.append_nil] at h
  have h := (PMF.mem_support_iff _ _).2 h
  simpa using h

/-- **Emulação sobre o ledger.** Se `π` emula `φ`, então `π` publicando pelo ledger emula
`φ` publicando pelo mesmo ledger, para quaisquer atrasos, ordens e defasagens escolhidos
pelo adversário. -/
theorem emulates_ledger [Inhabited I] {π φ : Machine I O} (h : Emulates π φ) :
    Emulates (π.ledger rcpt rs) (φ.ledger rcpt rs) := by
  refine emulates_compose h (ledgerCtx rcpt rs) 1 ?_
  intro c i r hr
  rcases i with i | cmd <;> simp [ledgerCtx, lpre] at hr <;> subst hr <;> simp

/-! ## Invariante das entradas -/

/-- **Toda entrada do ledger é o lote de saídas de uma ativação alcançável de `π`.**
Qualquer propriedade `Q` dos lotes de `π` vale, portanto, para toda entrada pendente
ou incluída. -/
theorem ledger_entries (π : Machine I O) (Q : List O → Prop)
    (hQ : ∀ s, MReach π s → ∀ i, ∀ so ∈ (π.step s i).support, Q (so.2.filter (onLedger rcpt))) :
    ∀ cs, MReach (π.ledger rcpt rs) cs →
      MReach π cs.2 ∧ ∀ e ∈ cs.1.pending ++ cs.1.chain, Q e := by
  intro cs h
  induction h with
  | init => exact ⟨.init, by simp [Machine.ledger, compose, ledgerCtx]⟩
  | @step cs i so _ hso ih =>
    obtain ⟨hr, hq⟩ := ih
    obtain ⟨c, s⟩ := cs
    rcases i with i | cmd
    · obtain ⟨so', hso', rfl⟩ := mem_ledger_inl hso
      refine ⟨.step i so' hr hso', ?_⟩
      intro e he
      simp only [lpostSt] at he
      split at he
      · exact hq e he
      · simp only [List.mem_append, List.mem_singleton] at he hq
        rcases he with (he | rfl) | he
        · exact hq e (Or.inl he)
        · exact hQ s hr i so' hso'
        · exact hq e (Or.inr he)
    · obtain rfl := mem_ledger_inr hso
      refine ⟨hr, ?_⟩
      intro e he
      rcases cmd with n | r | _
      · simp only [lcmd] at he
        split at he
        · rename_i hn
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with he | he | rfl
          · exact hq e (List.mem_append_left _ (List.mem_of_mem_eraseIdx he))
          · exact hq e (List.mem_append_right _ he)
          · exact hq _ (List.mem_append_left _ (List.getElem_mem hn))
        · exact hq e he
      · simp only [lcmd] at he
        split at he <;> exact hq e he
      · simp only [lcmd, List.nil_append, List.mem_append] at he
        rcases he with he | he
        · exact hq e (List.mem_append_right _ he)
        · exact hq e (List.mem_append_left _ he)

/-- **Transferência de segurança elemento a elemento.** Se nenhuma ativação de `π` produz
uma saída ruim, nenhuma ativação de `π` sobre o ledger produz: o ledger só atrasa,
reordena e reparte saídas que `π` produziu. -/
theorem ledger_safe (π : Machine I O) (bad : O → Prop)
    (h : SafeOut π fun os => ∃ o ∈ os, bad o) :
    SafeOut (π.ledger rcpt rs) fun os => ∃ o ∈ os, bad o := by
  have hent := ledger_entries (rcpt := rcpt) (rs := rs) π (fun e => ∀ o ∈ e, ¬ bad o)
    (fun s hs i so hso o ho hb => h s hs i so hso ⟨o, List.mem_of_mem_filter ho, hb⟩)
  intro cs hcs i so hso ⟨o, ho, hb⟩
  obtain ⟨hr, hq⟩ := hent cs hcs
  obtain ⟨c, s⟩ := cs
  rcases i with i | cmd
  · obtain ⟨so', hso', rfl⟩ := mem_ledger_inl hso
    exact h s hr i so' hso' ⟨o, List.mem_of_mem_filter ho, hb⟩
  · obtain rfl := mem_ledger_inr hso
    rcases cmd with n | r | _
    · simp only [lcmd] at ho; split at ho <;> simp at ho
    · simp only [lcmd] at ho
      split at ho
      · rename_i hn
        exact hq _ (List.mem_append_right _ (List.getElem_mem hn)) o
          (List.mem_of_mem_filter ho) hb
      · simp at ho
    · simp only [lcmd, List.mem_flatMap] at ho
      obtain ⟨r, -, e, he, ho⟩ := ho
      have he' := List.mem_of_mem_drop he
      simp only [List.mem_append] at he'
      rcases he' with he' | he'
      · exact hq e (List.mem_append_right _ he') o (List.mem_of_mem_filter ho) hb
      · exact hq e (List.mem_append_left _ he') o (List.mem_of_mem_filter ho) hb

/-! ## Leitura e sincronização -/

variable (rcpt) in
/-- O que o leitor `r` já leu: as suas partes das primeiras `ptr r` entradas. -/
def delivered (st : LSt O R) (r : R) : List O :=
  (st.chain.take (st.ptr r)).flatMap (part rcpt r)

/-- Ler entrega a `r` exatamente a sua parte da próxima entrada, e nada muda para os
outros leitores. -/
theorem delivered_read (st : LSt O R) (r : R) (h : st.ptr r < st.chain.length) :
    delivered rcpt (lcmd rcpt rs st (.read r)).1 r =
      delivered rcpt st r ++ (lcmd rcpt rs st (.read r)).2 ∧
    ∀ r', r' ≠ r → delivered rcpt (lcmd rcpt rs st (.read r)).1 r' = delivered rcpt st r' := by
  simp only [lcmd, h, dite_true, delivered]
  refine ⟨?_, fun r' hr' => by simp [Function.update_of_ne hr']⟩
  simp only [Function.update_self]
  rw [List.take_succ_eq_append_getElem h, List.flatMap_append]
  simp

variable (rs) in
/-- Estado sincronizado: nada pendente, todo leitor no fim da cadeia. -/
def Synced (st : LSt O R) : Prop := st.pending = [] ∧ ∀ r ∈ rs, st.ptr r = st.chain.length

variable (rcpt rs) in
theorem sync_synced (st : LSt O R) : Synced rs (lcmd rcpt rs st .sync).1 :=
  ⟨rfl, fun r hr => by simp [lcmd, hr]⟩

theorem delivered_synced {st : LSt O R} (h : Synced rs st) {r : R} (hr : r ∈ rs) :
    delivered rcpt st r = st.chain.flatMap (part rcpt r) := by
  simp [delivered, h.2 r hr]

theorem mem_delivered_synced {st : LSt O R} (h : Synced rs st) {r : R} (hr : r ∈ rs) (o : O) :
    o ∈ delivered rcpt st r ↔ ∃ e ∈ st.chain, o ∈ e ∧ rcpt o = some r := by
  rw [delivered_synced h hr]
  simp [List.mem_flatMap, part]

end DrmFormal.UC
