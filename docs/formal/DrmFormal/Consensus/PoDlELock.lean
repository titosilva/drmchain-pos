import DrmFormal.Consensus.PoDlE
import Mathlib.Data.Finset.Max

/-!
# PoDlE com travamento: segurança e *liveness*

A regra "um voto por altura" de `PoDlE.lean` dá segurança, mas mata a *liveness*: depois
de um bloco ignorado, ninguém honesto pode votar em outro bloco na mesma altura. Aqui
cada altura passa por **rodadas** (as épocas do artigo), com duas votações por rodada,
como no Tendermint:

1. o forjador propõe um bloco `b`, junto com a rodada `vr` de uma **pré-votação** de
   2/3 já obtida por `b` (se houver);
2. **pré-voto**: o nó honesto pré-vota `b` se `b` respeita a sua trava (`Allowed`);
3. **pré-commit**: quem viu 2/3 de pré-votos em `b` nesta rodada (uma *polka*)
   pré-commita `b` e passa a estar **travado** em `b`;
4. o bloco é **finalizado** com 2/3 de pré-commits na mesma rodada.

A trava de um nó é o seu pré-commit mais recente; ele só pré-vota outro bloco `b'` se
houver uma polka para `b'` numa rodada igual ou posterior à da trava.

Todas as regras são restrições sobre o conjunto `S` dos votos assinados (`Rules`), sem
estado local: a trava é lida dos próprios pré-commits do nó em `S`.

* `lock_safe`: com menos de 1/3 de peso bizantino, dois observadores quaisquer
  (com visões contidas em `S`) nunca finalizam blocos diferentes na mesma altura,
  para **qualquer** atraso de rede e qualquer número de rodadas.
* `live`: numa rodada **boa** (forjador honesto que conhece as polkas que justificam
  as travas honestas, e mensagens honestas entregues dentro dos prazos da rodada), todo
  honesto finaliza o bloco proposto.
* `chain_consistent`: com comitês determinados pelo prefixo finalizado, as cadeias
  finalizadas de dois observadores são comparáveis.
-/

namespace DrmFormal.PoDlE

open Finset

set_option linter.unusedSectionVars false

variable {V B : Type} [DecidableEq V] [DecidableEq B]

/-! ## Dois lemas de peso -/

/-- Dois conjuntos com 2/3 do peso cada, e menos de 1/3 bizantino: há um membro honesto
nos dois. -/
theorem Committee.exists_honest (C : Committee V) {byz A A' : Finset V}
    (hbyz : 3 * C.weight byz < C.total) (hA : 2 * C.total ≤ 3 * C.weight A)
    (hA' : 2 * C.total ≤ 3 * C.weight A') :
    ∃ v ∈ C.members, v ∈ A ∧ v ∈ A' ∧ v ∉ byz := by
  by_contra hno
  have hle : C.weight (A ∩ A') ≤ C.weight byz := by
    unfold Committee.weight
    refine sum_le_sum fun v hv => ?_
    by_cases h1 : v ∈ A ∩ A'
    · have : v ∈ byz := by
        by_contra hb; exact hno ⟨v, hv, (mem_inter.1 h1).1, (mem_inter.1 h1).2, hb⟩
      simp [h1, this]
    · simp [h1]
  have := C.weight_add_le A A'
  omega

/-- Se `A` contém todos os membros honestos, `A` e os bizantinos cobrem o comitê. -/
theorem Committee.total_le (C : Committee V) {byz A : Finset V}
    (h : ∀ v ∈ C.members, v ∉ byz → v ∈ A) : C.total ≤ C.weight A + C.weight byz := by
  unfold Committee.weight Committee.total
  rw [← sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  by_cases hb : v ∈ byz
  · simp [hb]
  · simp [h v hv hb, hb]

/-! ## Votos com rodada -/

inductive Kind | prevote | precommit
deriving DecidableEq

structure TVote (V B : Type) where
  voter  : V
  height : ℕ
  round  : ℕ
  kind   : Kind
  block  : B
deriving DecidableEq

/-- Quem emitiu o voto `k` em `b` na altura `h`, rodada `r`. -/
def tvoters (h : ℕ) (S : Finset (TVote V B)) (k : Kind) (r : ℕ) (b : B) : Finset V :=
  (S.filter fun a => a.height = h ∧ a.round = r ∧ a.kind = k ∧ a.block = b).image TVote.voter

theorem mem_tvoters {h : ℕ} {S : Finset (TVote V B)} {k : Kind} {r : ℕ} {b : B} {v : V} :
    v ∈ tvoters h S k r b ↔ (⟨v, h, r, k, b⟩ : TVote V B) ∈ S := by
  constructor
  · intro hv
    obtain ⟨⟨v', h', r', k', b'⟩, ha, rfl⟩ := mem_image.1 hv
    simp only [mem_filter] at ha
    obtain ⟨ha, rfl, rfl, rfl, rfl⟩ := ha
    exact ha
  · intro hv; exact mem_image.2 ⟨_, mem_filter.2 ⟨hv, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem tvoters_mono {h : ℕ} {S T : Finset (TVote V B)} (hST : S ⊆ T) (k : Kind) (r : ℕ)
    (b : B) : tvoters h S k r b ⊆ tvoters h T k r b :=
  image_subset_image (filter_subset_filter _ hST)

/-- *Polka*: 2/3 do peso do comitê pré-votou `b` na rodada `r`. -/
def Polka (C : Committee V) (h : ℕ) (S : Finset (TVote V B)) (r : ℕ) (b : B) : Prop :=
  2 * C.total ≤ 3 * C.weight (tvoters h S .prevote r b)

/-- 2/3 do peso do comitê pré-commitou `b` na rodada `r`. -/
def Commit (C : Committee V) (h : ℕ) (S : Finset (TVote V B)) (r : ℕ) (b : B) : Prop :=
  2 * C.total ≤ 3 * C.weight (tvoters h S .precommit r b)

/-- O observador que viu `S` finalizou `b` na altura `h`. -/
def Finalized (C : Committee V) (h : ℕ) (S : Finset (TVote V B)) (b : B) : Prop :=
  ∃ r, Commit C h S r b

theorem Polka.mono {C : Committee V} {h : ℕ} {S T : Finset (TVote V B)} (hST : S ⊆ T)
    {r : ℕ} {b : B} (hp : Polka C h S r b) : Polka C h T r b :=
  le_trans hp (Nat.mul_le_mul_left _ (C.weight_mono (tvoters_mono hST _ r b)))

theorem Commit.mono {C : Committee V} {h : ℕ} {S T : Finset (TVote V B)} (hST : S ⊆ T)
    {r : ℕ} {b : B} (hp : Commit C h S r b) : Commit C h T r b :=
  le_trans hp (Nat.mul_le_mul_left _ (C.weight_mono (tvoters_mono hST _ r b)))

/-! ## Regras do nó honesto -/

/-- **Trava.** O nó `v` pode pré-votar `b` na rodada `r` se, sendo `c` o seu pré-commit
mais recente antes de `r` (se houver), `c` é em `b` ou existe uma polka para `b` numa
rodada `r'` com `c.round ≤ r' < r` (destravamento). -/
def Allowed (C : Committee V) (h : ℕ) (S : Finset (TVote V B)) (v : V) (r : ℕ) (b : B) :
    Prop :=
  ∀ c ∈ S, c.voter = v → c.height = h → c.kind = .precommit → c.round < r →
    (∀ d ∈ S, d.voter = v → d.height = h → d.kind = .precommit → d.round < r →
      d.round ≤ c.round) →
    c.block = b ∨ ∃ r', c.round ≤ r' ∧ r' < r ∧ Polka C h S r' b

/-- As regras do nó honesto, como restrições sobre os votos assinados `S` na altura `h`:
um voto de cada tipo por rodada; pré-commit só com polka; pré-voto só se respeita a
trava. -/
structure Rules (C : Committee V) (h : ℕ) (byz : Finset V) (S : Finset (TVote V B)) :
    Prop where
  one : ∀ a ∈ S, ∀ c ∈ S, a.voter = c.voter → a.voter ∉ byz → a.height = h → c.height = h →
    a.round = c.round → a.kind = c.kind → a.block = c.block
  pc_polka : ∀ a ∈ S, a.voter ∉ byz → a.height = h → a.kind = .precommit →
    Polka C h S a.round a.block
  lock : ∀ a ∈ S, a.voter ∉ byz → a.height = h → a.kind = .prevote →
    Allowed C h S a.voter a.round a.block

/-! ## Segurança -/

section Safety

variable {C : Committee V} {h : ℕ} {byz : Finset V} {S : Finset (TVote V B)}

/-- Há no máximo uma polka por rodada. -/
theorem polka_unique (R : Rules C h byz S) (hbyz : 3 * C.weight byz < C.total) {r : ℕ}
    {b c : B} (hb : Polka C h S r b) (hc : Polka C h S r c) : b = c := by
  obtain ⟨v, -, hv1, hv2, hv⟩ := C.exists_honest hbyz hb hc
  exact R.one _ (mem_tvoters.1 hv1) _ (mem_tvoters.1 hv2) rfl hv rfl rfl rfl rfl

/-- Um bloco finalizado na rodada `r` teve uma polka na rodada `r`. -/
theorem commit_polka (R : Rules C h byz S) (hbyz : 3 * C.weight byz < C.total) {r : ℕ}
    {b : B} (hb : Commit C h S r b) : Polka C h S r b := by
  obtain ⟨v, -, hv1, -, hv⟩ := C.exists_honest (A := tvoters h S .precommit r b) hbyz hb hb
  have hm : (⟨v, h, r, .precommit, b⟩ : TVote V B) ∈ S := mem_tvoters.1 hv1
  have hp := R.pc_polka _ hm hv rfl rfl
  exact hp

/-- Um nó honesto que pré-commitou `b` na rodada `r` e pré-votou `c ≠ b` numa rodada
posterior `t` viu uma polka para `c` em alguma rodada de `[r, t)`. -/
theorem relock (R : Rules C h byz S) {v : V} (hv : v ∉ byz) {r t : ℕ} {b c : B}
    (hpc : (⟨v, h, r, .precommit, b⟩ : TVote V B) ∈ S)
    (hpv : (⟨v, h, t, .prevote, c⟩ : TVote V B) ∈ S) (hrt : r < t) :
    c = b ∨ ∃ r', r ≤ r' ∧ r' < t ∧ Polka C h S r' c := by
  set P := S.filter fun d => d.voter = v ∧ d.height = h ∧ d.kind = .precommit ∧ d.round < t
  have hmem : (⟨v, h, r, .precommit, b⟩ : TVote V B) ∈ P :=
    mem_filter.2 ⟨hpc, rfl, rfl, rfl, hrt⟩
  obtain ⟨d, hd, hmax⟩ := P.exists_max_image TVote.round ⟨_, hmem⟩
  obtain ⟨hdS, hdv, hdh, hdk, hdt⟩ := mem_filter.1 hd
  have hrd : r ≤ d.round := hmax _ hmem
  have hl := R.lock _ hpv hv rfl rfl d hdS hdv hdh hdk hdt
    (fun d' hd' h1 h2 h3 h4 => hmax d' (mem_filter.2 ⟨hd', h1, h2, h3, h4⟩))
  rcases hl with hdc | ⟨r', h1, h2, h3⟩
  · by_cases hcb : c = b
    · exact .inl hcb
    · refine .inr ⟨d.round, hrd, hdt, ?_⟩
      have := R.pc_polka d hdS (hdv ▸ hv) hdh hdk
      rwa [hdc] at this
  · exact .inr ⟨r', le_trans hrd h1, h2, h3⟩

/-- **Trava.** Depois que `b` é finalizado na rodada `r`, toda polka de uma rodada
`t ≥ r` é para `b`. -/
theorem locked (R : Rules C h byz S) (hbyz : 3 * C.weight byz < C.total) {r : ℕ} {b : B}
    (hb : Commit C h S r b) : ∀ t, r ≤ t → ∀ c, Polka C h S t c → c = b := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro hrt c hc
    rcases eq_or_lt_of_le hrt with rfl | hlt
    · exact (polka_unique R hbyz (commit_polka R hbyz hb) hc).symm
    · by_contra hne
      obtain ⟨v, -, hv1, hv2, hv⟩ := C.exists_honest hbyz hb hc
      rcases relock R hv (mem_tvoters.1 hv1) (mem_tvoters.1 hv2) hlt with h | ⟨r', h1, h2, h3⟩
      · exact hne h
      · exact hne (ih r' h2 h1 c h3)

/-- Dois blocos finalizados na mesma altura são iguais. -/
theorem commit_unique (R : Rules C h byz S) (hbyz : 3 * C.weight byz < C.total) {r r' : ℕ}
    {b b' : B} (hb : Commit C h S r b) (hb' : Commit C h S r' b') : b = b' := by
  rcases le_total r r' with hle | hle
  · exact (locked R hbyz hb r' hle b' (commit_polka R hbyz hb')).symm
  · exact locked R hbyz hb' r hle b (commit_polka R hbyz hb)

/-- **Segurança com travamento.** Com menos de 1/3 de peso bizantino e honestos seguindo
as regras, dois observadores com visões quaisquer contidas nos votos assinados nunca
finalizam blocos diferentes na mesma altura, qualquer que seja o atraso da rede e o
número de rodadas. -/
theorem lock_safe (R : Rules C h byz S) (hbyz : 3 * C.weight byz < C.total)
    {S₁ S₂ : Finset (TVote V B)} (h₁ : S₁ ⊆ S) (h₂ : S₂ ⊆ S) {b b' : B}
    (hb : Finalized C h S₁ b) (hb' : Finalized C h S₂ b') : b = b' := by
  obtain ⟨r, hr⟩ := hb
  obtain ⟨r', hr'⟩ := hb'
  exact commit_unique R hbyz (hr.mono h₁) (hr'.mono h₂)

end Safety

/-! ## *Liveness* -/

/-- **Liveness numa rodada boa.** Hipóteses sobre a rodada `r` da altura `h`:

* menos de 1/3 de peso bizantino;
* o forjador é honesto e propõe `b` com a rodada `vr` de uma polka anterior para `b`
  (se houver) — `hvr`;
* `hsync`: toda trava honesta anterior é em `b` ou de uma rodada `≤ vr`. É o que
  garante a regra do forjador "propor o bloco da polka mais recente que viu" depois
  da estabilização da rede: a polka que justificou cada trava honesta chegou a ele;
* os honestos seguem as regras: pré-votam `b` se a trava permite (`hpv`) e pré-commitam
  `b` se viram uma polka para `b` nesta rodada (`hpc`);
* sincronia da rodada: os pré-votos honestos chegam a todos os honestos antes do prazo
  do pré-commit (`hd₁`), e os pré-commits honestos antes do fim da rodada (`hd₂`).

Então todo nó honesto finaliza `b` na rodada `r`. Os votos assim emitidos respeitam
`Rules`: o pré-voto exige `Allowed`, e o pré-commit exige uma polka vista, contida nos
votos assinados (`Polka.mono`). -/
theorem live (C : Committee V) (h : ℕ) {byz : Finset V} (hbyz : 3 * C.weight byz < C.total)
    {S : Finset (TVote V B)} {r : ℕ} {b : B} (vr : Option ℕ)
    (hvr : ∀ x, vr = some x → x < r ∧ Polka C h S x b)
    (hsync : ∀ c ∈ S, c.voter ∈ C.members → c.voter ∉ byz → c.height = h →
      c.kind = .precommit → c.round < r → c.block = b ∨ ∃ x, vr = some x ∧ c.round ≤ x)
    (view₁ view₂ : V → Finset (TVote V B))
    (hpv : ∀ v ∈ C.members, v ∉ byz → Allowed C h S v r b →
      (⟨v, h, r, .prevote, b⟩ : TVote V B) ∈ S)
    (hd₁ : ∀ v ∈ C.members, v ∉ byz → ∀ w ∈ C.members, w ∉ byz →
      (⟨w, h, r, .prevote, b⟩ : TVote V B) ∈ S → (⟨w, h, r, .prevote, b⟩ : TVote V B) ∈ view₁ v)
    (hpc : ∀ v ∈ C.members, v ∉ byz → Polka C h (view₁ v) r b →
      (⟨v, h, r, .precommit, b⟩ : TVote V B) ∈ S)
    (hd₂ : ∀ v ∈ C.members, v ∉ byz → ∀ w ∈ C.members, w ∉ byz →
      (⟨w, h, r, .precommit, b⟩ : TVote V B) ∈ S →
      (⟨w, h, r, .precommit, b⟩ : TVote V B) ∈ view₂ v) :
    ∀ v ∈ C.members, v ∉ byz → Commit C h (view₂ v) r b := by
  have hall : ∀ v ∈ C.members, v ∉ byz → Allowed C h S v r b := by
    intro v hvm hvb c hc hcv hch hck hcr _
    rcases hsync c hc (hcv ▸ hvm) (hcv ▸ hvb) hch hck hcr with hb | ⟨x, hx, hle⟩
    · exact .inl hb
    · exact .inr ⟨x, hle, (hvr x hx).1, (hvr x hx).2⟩
  have hpolka : ∀ v ∈ C.members, v ∉ byz → Polka C h (view₁ v) r b := by
    intro v hvm hvb
    have := C.total_le (byz := byz) (A := tvoters h (view₁ v) .prevote r b)
      fun w hwm hwb => mem_tvoters.2 (hd₁ v hvm hvb w hwm hwb (hpv w hwm hwb (hall w hwm hwb)))
    unfold Polka; omega
  intro v hvm hvb
  have := C.total_le (byz := byz) (A := tvoters h (view₂ v) .precommit r b)
    fun w hwm hwb => mem_tvoters.2 (hd₂ v hvm hvb w hwm hwb (hpc w hwm hwb (hpolka w hwm hwb)))
  unfold Commit; omega

/-! ## Cadeias -/

/-- Consistência de cadeias a partir de qualquer regra de decisão segura por prefixo. -/
theorem comparable_of_safe {D₁ D₂ : List B → B → Prop}
    (hsafe : ∀ p b b', D₁ p b → D₂ p b' → b = b') {c₁ c₂ : List B}
    (f₁ : ∀ i (hi : i < c₁.length), D₁ (c₁.take i) c₁[i])
    (f₂ : ∀ i (hi : i < c₂.length), D₂ (c₂.take i) c₂[i]) : c₁ <+: c₂ ∨ c₂ <+: c₁ := by
  have ht : ∀ i, i ≤ c₁.length → i ≤ c₂.length → c₁.take i = c₂.take i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi₁ hi₂
      have e := ih (by omega) (by omega)
      have d₁ := f₁ i (by omega)
      rw [e] at d₁
      have heq : c₁[i] = c₂[i] := hsafe _ _ _ d₁ (f₂ i (by omega))
      rw [List.take_succ_eq_append_getElem (by omega), List.take_succ_eq_append_getElem (by omega),
        e, heq]
  rcases le_total c₁.length c₂.length with hl | hl
  · exact .inl (prefix_of_take (ht _ le_rfl hl))
  · exact .inr (prefix_of_take (ht _ hl le_rfl).symm)

/-- **Consistência das cadeias com travamento.** Comitê de cada altura determinado pelo
prefixo finalizado, menos de 1/3 bizantino em todo comitê e honestos seguindo as
regras em toda altura: as cadeias finalizadas de dois observadores são comparáveis. -/
theorem chain_consistent (comm : List B → Committee V) {byz : Finset V}
    (hbyz : ∀ p, 3 * (comm p).weight byz < (comm p).total)
    {S S₁ S₂ : Finset (TVote V B)} (R : ∀ p, Rules (comm p) p.length byz S)
    (h₁ : S₁ ⊆ S) (h₂ : S₂ ⊆ S) {c₁ c₂ : List B}
    (f₁ : ∀ i (hi : i < c₁.length), Finalized (comm (c₁.take i)) i S₁ c₁[i])
    (f₂ : ∀ i (hi : i < c₂.length), Finalized (comm (c₂.take i)) i S₂ c₂[i]) :
    c₁ <+: c₂ ∨ c₂ <+: c₁ := by
  refine comparable_of_safe (D₁ := fun p b => Finalized (comm p) p.length S₁ b)
    (D₂ := fun p b => Finalized (comm p) p.length S₂ b)
    (fun p b b' hb hb' => lock_safe (R p) (hbyz p) h₁ h₂ hb hb') ?_ ?_
  · intro i hi
    have := f₁ i hi
    simpa [List.length_take, Nat.min_eq_left hi.le] using this
  · intro i hi
    have := f₂ i hi
    simpa [List.length_take, Nat.min_eq_left hi.le] using this

end DrmFormal.PoDlE
