import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort

/-!
# PoDlE: segurança da votação por supermaioria

Modelo da etapa de proposta e votação do PoDlE (artigo, Seção "Block Forgery in
Epochs"). Um comitê tem membros e tokens comprometidos; um bloco é **aceito** com 2/3
dos votos, ponderados por tokens.

## Resultados positivos

* `accountable`: se dois resultados diferentes (por exemplo, dois blocos, ou aceitar e
  rejeitar o mesmo bloco) obtêm 2/3 do **peso total do comitê** na mesma altura, os
  membros que assinaram votos conflitantes somam pelo menos 1/3 do peso. São
  identificáveis pelas assinaturas, e portanto puníveis (*accountable safety*, como no
  Casper FFG).
* `safe`: com menos de 1/3 de peso bizantino, isso nunca acontece.
* `consistent`: se o comitê de cada altura é **determinado pela cadeia já finalizada**,
  um membro honesto vota **uma vez por altura** e todo comitê tem menos de 1/3 de peso
  bizantino, então as cadeias finalizadas de dois observadores quaisquer são
  comparáveis (uma é prefixo da outra), para **qualquer** atraso de rede. A versão sem
  hipótese de honestidade é `accountable_chain`.

## Contraexemplos (todos sem nenhum nó bizantino)

* `gap_received_quorum`: se os 2/3 forem contados sobre os votos **recebidos** (e não
  sobre o peso do comitê), uma partição produz dois blocos aceitos.
* `gap_local_committee`: se o comitê for calculado a partir das revelações que **cada
  nó recebeu** a tempo (como no artigo), observadores com visões diferentes formam
  comitês disjuntos e aceitam blocos diferentes.
* `gap_revote`: com a regra "um voto por **época**" e sem travamento, um bloco aceito
  por um observador e "ignorado" por outro é substituído na época seguinte, na mesma
  altura.
* `gap_capture`: a escolha dos `N` maiores compromissos permite que um adversário com
  menos de 1/3 dos tokens comprometidos ocupe o comitê inteiro: a hipótese "menos de
  1/3 por comitê" não decorre de uma hipótese global.
* `gap_fork_choice`: a regra de fork "maior soma de tokens dos votantes" pode preferir
  uma cadeia que não contém um bloco aceito: aceitar não é finalizar.
-/

namespace DrmFormal.PoDlE

open Finset

set_option linter.unusedSectionVars false

/-! ## Comitês e pesos -/

/-- Comitê: membros e tokens comprometidos por cada um. -/
structure Committee (V : Type) where
  members : Finset V
  w       : V → ℕ

variable {V B : Type} [DecidableEq V] [DecidableEq B]

def Committee.total (C : Committee V) : ℕ := ∑ v ∈ C.members, C.w v

/-- Peso, dentro do comitê, de um conjunto de nós. -/
def Committee.weight (C : Committee V) (S : Finset V) : ℕ :=
  ∑ v ∈ C.members, if v ∈ S then C.w v else 0

theorem Committee.weight_mono (C : Committee V) {S T : Finset V} (h : S ⊆ T) :
    C.weight S ≤ C.weight T :=
  sum_le_sum fun v _ => by split_ifs with h1 h2 <;> simp_all [Finset.subset_iff]

theorem Committee.weight_le_total (C : Committee V) (S : Finset V) : C.weight S ≤ C.total :=
  sum_le_sum fun v _ => by split_ifs <;> simp

/-- Inclusão–exclusão, na forma de desigualdade. -/
theorem Committee.weight_add_le (C : Committee V) (S T : Finset V) :
    C.weight S + C.weight T ≤ C.total + C.weight (S ∩ T) := by
  unfold Committee.weight Committee.total
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases h1 : v ∈ S <;> by_cases h2 : v ∈ T <;> simp [h1, h2]

/-! ## Votos -/

inductive Choice (B : Type) | yes (b : B) | no (b : B)
deriving DecidableEq

/-- Um voto assinado: votante, altura e escolha. -/
structure Vote (V B : Type) where
  voter  : V
  height : ℕ
  choice : Choice B
deriving DecidableEq

/-- Quem votou `x` na altura `h`. -/
def voters (S : Finset (Vote V B)) (h : ℕ) (x : Choice B) : Finset V :=
  (S.filter fun a => a.height = h ∧ a.choice = x).image Vote.voter

/-- `x` obteve 2/3 do peso **total do comitê** na altura `h`. -/
def Decides (C : Committee V) (S : Finset (Vote V B)) (h : ℕ) (x : Choice B) : Prop :=
  2 * C.total ≤ 3 * C.weight (voters S h x)

instance (C : Committee V) (S : Finset (Vote V B)) (h : ℕ) (x : Choice B) :
    Decidable (Decides C S h x) := by unfold Decides; infer_instance

/-- Quem assinou dois votos diferentes na altura `h`: a evidência é o par de votos. -/
def equivocators (S : Finset (Vote V B)) (h : ℕ) : Finset V :=
  (S.image Vote.voter).filter fun v =>
    ∃ a ∈ S, ∃ b ∈ S, a.voter = v ∧ b.voter = v ∧ a.height = h ∧ b.height = h ∧
      a.choice ≠ b.choice

theorem voters_mono {S T : Finset (Vote V B)} (hST : S ⊆ T) (h : ℕ) (x : Choice B) :
    voters S h x ⊆ voters T h x :=
  image_subset_image (filter_subset_filter _ hST)

/-- Votos vistos por um observador são parte dos votos assinados: decidir é monótono. -/
theorem Decides.mono {C : Committee V} {S T : Finset (Vote V B)} (hST : S ⊆ T) {h : ℕ}
    {x : Choice B} (hd : Decides C S h x) : Decides C T h x :=
  le_trans hd (Nat.mul_le_mul_left _ (C.weight_mono (voters_mono hST h x)))

theorem inter_voters_sub (S : Finset (Vote V B)) (h : ℕ) {x y : Choice B} (hxy : x ≠ y) :
    voters S h x ∩ voters S h y ⊆ equivocators S h := by
  intro v hv
  simp only [mem_inter, voters, mem_image, mem_filter] at hv
  obtain ⟨⟨a, ⟨ha, hah, hax⟩, rfl⟩, ⟨b, ⟨hb, hbh, hby⟩, hbv⟩⟩ := hv
  simp only [equivocators, mem_filter, mem_image]
  exact ⟨⟨a, ha, rfl⟩, a, ha, b, hb, rfl, hbv, hah, hbh, by rw [hax, hby]; exact hxy⟩

/-! ## Segurança responsabilizável -/

/-- **Accountable safety.** Dois resultados diferentes com 2/3 do peso do comitê na
mesma altura implicam que pelo menos 1/3 do peso assinou votos conflitantes. -/
theorem accountable (C : Committee V) (S : Finset (Vote V B)) (h : ℕ) {x y : Choice B}
    (hxy : x ≠ y) (hx : Decides C S h x) (hy : Decides C S h y) :
    C.total ≤ 3 * C.weight (equivocators S h) := by
  have h1 := C.weight_add_le (voters S h x) (voters S h y)
  have h2 := C.weight_mono (inter_voters_sub S h hxy)
  unfold Decides at hx hy
  omega

/-- Um nó honesto assina no máximo um voto por altura. -/
def OneVotePerHeight (byz : Finset V) (S : Finset (Vote V B)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a.voter = b.voter → a.voter ∉ byz → a.height = b.height →
    a.choice = b.choice

theorem equivocators_sub {byz : Finset V} {S : Finset (Vote V B)}
    (hon : OneVotePerHeight byz S) (h : ℕ) : equivocators S h ⊆ byz := by
  intro v hv
  simp only [equivocators, mem_filter] at hv
  obtain ⟨-, a, ha, b, hb, hav, hbv, hah, hbh, hne⟩ := hv
  by_contra hvb
  exact hne (hon a ha b hb (hav.trans hbv.symm) (hav ▸ hvb) (hah.trans hbh.symm))

/-- **Segurança.** Com menos de 1/3 do peso bizantino e um voto por altura para os
honestos, dois observadores (com conjuntos de votos quaisquer, contidos no que foi
assinado) nunca decidem resultados diferentes na mesma altura. -/
theorem safe (C : Committee V) {byz : Finset V} (hbyz : 3 * C.weight byz < C.total)
    {S S₁ S₂ : Finset (Vote V B)} (hon : OneVotePerHeight byz S) (h₁ : S₁ ⊆ S) (h₂ : S₂ ⊆ S)
    (h : ℕ) {x y : Choice B} (hx : Decides C S₁ h x) (hy : Decides C S₂ h y) : x = y := by
  by_contra hxy
  have := accountable C S h hxy (hx.mono h₁) (hy.mono h₂)
  have := C.weight_mono (equivocators_sub hon h)
  omega

/-! ## Cadeias finalizadas -/

/-- Cadeia finalizada por um observador que viu os votos `S`: cada bloco foi aceito
pelo comitê determinado pelo prefixo anterior. -/
def Final (comm : List B → Committee V) (S : Finset (Vote V B)) (ch : List B) : Prop :=
  ∀ i (hi : i < ch.length), Decides (comm (ch.take i)) S i (.yes ch[i])

theorem take_agree {comm : List B → Committee V} {S S₁ S₂ : Finset (Vote V B)}
    (hS₁ : S₁ ⊆ S) (hS₂ : S₂ ⊆ S)
    (hE : ∀ p : List B, 3 * (comm p).weight (equivocators S p.length) < (comm p).total)
    {c₁ c₂ : List B} (f₁ : Final comm S₁ c₁) (f₂ : Final comm S₂ c₂) :
    ∀ i, i ≤ c₁.length → i ≤ c₂.length → c₁.take i = c₂.take i := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi₁ hi₂
    have e := ih (by omega) (by omega)
    have d₁ := (f₁ i (by omega)).mono hS₁
    have d₂ := (f₂ i (by omega)).mono hS₂
    rw [e] at d₁
    have hlen : (c₂.take i).length = i := by simp; omega
    have heq : c₁[i] = c₂[i] := by
      by_contra hne
      have := accountable _ S i (fun h => hne (Choice.yes.inj h)) d₁ d₂
      have := hE (c₂.take i)
      rw [hlen] at this
      omega
    rw [List.take_succ_eq_append_getElem (by omega), List.take_succ_eq_append_getElem (by omega),
      e, heq]

theorem prefix_of_take {l₁ l₂ : List B}
    (e : l₁.take l₁.length = l₂.take l₁.length) : l₁ <+: l₂ := by
  rw [List.take_length] at e
  rw [e]; exact List.take_prefix _ _

/-- **Consistência responsabilizável das cadeias.** Se as cadeias finalizadas de dois
observadores não são comparáveis, então em algum prefixo comum `p` pelo menos 1/3 do
peso do comitê `comm p` assinou votos conflitantes na altura seguinte. -/
theorem accountable_chain (comm : List B → Committee V) {S S₁ S₂ : Finset (Vote V B)}
    (hS₁ : S₁ ⊆ S) (hS₂ : S₂ ⊆ S) {c₁ c₂ : List B}
    (f₁ : Final comm S₁ c₁) (f₂ : Final comm S₂ c₂) (hnc : ¬ (c₁ <+: c₂ ∨ c₂ <+: c₁)) :
    ∃ p : List B, (comm p).total ≤ 3 * (comm p).weight (equivocators S p.length) := by
  by_contra hno
  simp only [not_exists, not_le] at hno
  have ht := take_agree hS₁ hS₂ hno f₁ f₂
  rcases le_total c₁.length c₂.length with hl | hl
  · exact hnc (.inl (prefix_of_take (ht _ le_rfl hl)))
  · exact hnc (.inr (prefix_of_take (ht _ hl le_rfl).symm))

/-- **Consistência.** Comitê determinado pela cadeia finalizada, um voto por altura para
os honestos e menos de 1/3 de peso bizantino em todo comitê: as cadeias finalizadas de
dois observadores quaisquer são comparáveis, qualquer que seja o atraso da rede (os
observadores podem ter visto conjuntos de votos diferentes). -/
theorem consistent (comm : List B → Committee V) {byz : Finset V}
    (hbyz : ∀ p, 3 * (comm p).weight byz < (comm p).total)
    {S S₁ S₂ : Finset (Vote V B)} (hon : OneVotePerHeight byz S) (hS₁ : S₁ ⊆ S) (hS₂ : S₂ ⊆ S)
    {c₁ c₂ : List B} (f₁ : Final comm S₁ c₁) (f₂ : Final comm S₂ c₂) :
    c₁ <+: c₂ ∨ c₂ <+: c₁ := by
  by_contra hnc
  obtain ⟨p, hp⟩ := accountable_chain comm hS₁ hS₂ f₁ f₂ hnc
  have := (comm p).weight_mono (equivocators_sub hon p.length)
  have := hbyz p
  omega

/-! ## Contraexemplos: as regras do artigo, sem nenhum nó bizantino -/

/-- Comitê com pesos dados por uma lista `(nó, tokens)`. -/
def ofList (l : List (ℕ × ℕ)) : Committee ℕ where
  members := (l.map Prod.fst).toFinset
  w := fun v => ((l.find? fun e => e.1 = v).map Prod.snd).getD 0

/-- Nenhum nó assinou dois votos na mesma altura (todos honestos). -/
def NoEquivocation (S : Finset (Vote ℕ ℕ)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a.voter = b.voter → a.height = b.height → a.choice = b.choice

instance (S : Finset (Vote ℕ ℕ)) : Decidable (NoEquivocation S) := by
  unfold NoEquivocation; infer_instance

theorem noEquivocation_iff (S : Finset (Vote ℕ ℕ)) :
    NoEquivocation S ↔ OneVotePerHeight (∅ : Finset ℕ) S := by
  simp [NoEquivocation, OneVotePerHeight]

/-! ### 1. Quórum sobre os votos recebidos -/

/-- Regra alternativa: 2/3 **dos votos recebidos** (e não do peso do comitê). -/
def DecidesRecv (C : Committee V) (S : Finset (Vote V B)) (h : ℕ) (x : Choice B) : Prop :=
  2 * C.weight ((S.filter fun a => a.height = h).image Vote.voter) ≤ 3 * C.weight (voters S h x)

instance (C : Committee V) (S : Finset (Vote V B)) (h : ℕ) (x : Choice B) :
    Decidable (DecidesRecv C S h x) := by unfold DecidesRecv; infer_instance

def C3 : Committee ℕ := ofList [(0, 1), (1, 1), (2, 1)]
def partA : Finset (Vote ℕ ℕ) := {⟨0, 0, .yes 0⟩, ⟨1, 0, .yes 0⟩}
def partB : Finset (Vote ℕ ℕ) := {⟨2, 0, .yes 1⟩}

/-- Partição `{0,1} | {2}`, todos honestos: com a regra sobre votos recebidos, os dois
lados aceitam blocos diferentes; com a regra sobre o peso do comitê, o lado minoritário
não decide nada. -/
theorem gap_received_quorum :
    NoEquivocation (partA ∪ partB) ∧
    DecidesRecv C3 partA 0 (.yes 0) ∧ DecidesRecv C3 partB 0 (.yes 1) ∧
    ¬ Decides C3 partB 0 (.yes 1) := by decide

/-! ### 2. Comitê calculado a partir da visão local -/

/-- Os `N` maiores compromissos entre as revelações recebidas (regra do artigo). -/
def topN (N : ℕ) (reveals : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((reveals.insertionSort fun a b => b.2 ≤ a.2)).take N

def localCommittee (N : ℕ) (reveals : List (ℕ × ℕ)) : Committee ℕ := ofList (topN N reveals)

def revealsAll : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4)]
/-- O observador B não recebeu a tempo as revelações dos nós 2 e 3. -/
def revealsLate : List (ℕ × ℕ) := [(0, 1), (1, 2)]
def votesViews : Finset (Vote ℕ ℕ) :=
  {⟨3, 0, .yes 0⟩, ⟨2, 0, .yes 0⟩, ⟨1, 0, .yes 1⟩, ⟨0, 0, .yes 1⟩}

/-- Comitê de 2 membros, todos honestos, cada nó vota uma vez: o observador que recebeu
todas as revelações aceita o bloco 0; o que perdeu duas aceita o bloco 1. -/
theorem gap_local_committee :
    NoEquivocation votesViews ∧
    Decides (localCommittee 2 revealsAll) votesViews 0 (.yes 0) ∧
    Decides (localCommittee 2 revealsLate) votesViews 0 (.yes 1) := by decide

/-! ### 3. Um voto por época, sem travamento -/

/-- Voto com época: a regra do artigo decide por época e o nó honesto vota uma vez por
época. -/
structure EVote where
  voter  : ℕ
  epoch  : ℕ
  choice : Choice ℕ
deriving DecidableEq

def votersE (S : Finset EVote) (e : ℕ) (x : Choice ℕ) : Finset ℕ :=
  (S.filter fun a => a.epoch = e ∧ a.choice = x).image EVote.voter

def DecidesE (C : Committee ℕ) (S : Finset EVote) (e : ℕ) (x : Choice ℕ) : Prop :=
  2 * C.total ≤ 3 * C.weight (votersE S e x)

instance (C : Committee ℕ) (S : Finset EVote) (e : ℕ) (x : Choice ℕ) :
    Decidable (DecidesE C S e x) := by unfold DecidesE; infer_instance

def OneVotePerEpoch (S : Finset EVote) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a.voter = b.voter → a.epoch = b.epoch → a.choice = b.choice

instance (S : Finset EVote) : Decidable (OneVotePerEpoch S) := by
  unfold OneVotePerEpoch; infer_instance

/-- Todos votam no bloco 0 na época 0 e no bloco 1 na época 1 (mesma altura). -/
def votesEpochs : Finset EVote :=
  {⟨0, 0, .yes 0⟩, ⟨1, 0, .yes 0⟩, ⟨2, 0, .yes 0⟩,
   ⟨0, 1, .yes 1⟩, ⟨1, 1, .yes 1⟩, ⟨2, 1, .yes 1⟩}
/-- O observador A recebeu a tempo os votos da época 0. -/
def viewA : Finset EVote := {⟨0, 0, .yes 0⟩, ⟨1, 0, .yes 0⟩, ⟨2, 0, .yes 0⟩}
/-- O observador B (e os votantes) receberam só um voto da época 0 antes do prazo: para
eles o bloco foi "ignorado", e a altura foi reaberta na época 1. -/
def viewB : Finset EVote := {⟨0, 0, .yes 0⟩, ⟨0, 1, .yes 1⟩, ⟨1, 1, .yes 1⟩, ⟨2, 1, .yes 1⟩}

theorem gap_revote :
    OneVotePerEpoch votesEpochs ∧ viewA ⊆ votesEpochs ∧ viewB ⊆ votesEpochs ∧
    DecidesE C3 viewA 0 (.yes 0) ∧
    ¬ DecidesE C3 viewB 0 (.yes 0) ∧ ¬ DecidesE C3 viewB 0 (.no 0) ∧
    DecidesE C3 viewB 1 (.yes 1) := by decide

/-! ### 4. Captura do comitê -/

/-- Nove nós honestos comprometem 1 token cada; o adversário divide 4 tokens em duas
identidades de 2 tokens. -/
def commitsCapture : List (ℕ × ℕ) :=
  [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (100, 2), (101, 2)]

def advIds : Finset ℕ := {100, 101}

/-- O adversário tem menos de 1/3 dos tokens comprometidos (4 de 13), mas o comitê dos
2 maiores compromissos é inteiramente seu. -/
theorem gap_capture :
    3 * (ofList commitsCapture).weight advIds < (ofList commitsCapture).total ∧
    (localCommittee 2 commitsCapture).weight advIds = (localCommittee 2 commitsCapture).total ∧
    0 < (localCommittee 2 commitsCapture).total := by decide

/-! ### 5. Regra de fork e finalidade -/

/-- Peso de uma cadeia na regra do artigo: soma dos tokens dos votantes de cada bloco. -/
def chainWeight (ch : List (ℕ × ℕ)) : ℕ := (ch.map Prod.snd).sum

/-- Uma cadeia com um bloco aceito por um comitê de peso 9 perde para uma cadeia de dois
blocos com votantes de peso 5 cada, que não contém o bloco aceito. -/
theorem gap_fork_choice :
    chainWeight [(7, 9)] < chainWeight [(8, 5), (9, 5)] ∧ (7, 9) ∉ [(8, 5), (9, 5)] := by
  decide

end DrmFormal.PoDlE
