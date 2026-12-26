import DrmFormal.UC.Ledger
import DrmFormal.UC.PDPrHHConsequences
import DrmFormal.UC.PDPrHHCompose

/-!
# π_HH sobre um ledger imperfeito

Até aqui o ledger do PDPr-HH era perfeito: uma liquidação publicada chegava na mesma
ativação a todas as partes. Aqui as saídas de partes (`out p _`) e as públicas
(`pub _`) passam pelo ledger de `UC.Ledger`: o adversário escolhe quando e em que ordem
as entradas entram na cadeia e quando cada leitor (P, C, M, público) as lê.

Resultados, para todo padrão de corrupção:

* `real_ledger_emulates`: π_HH sobre o ledger emula `F_PDPr` sobre o mesmo ledger;
* `real_ledger_correct`, `real_ledger_blame_sound`: correção e culpa correta valem
  para qualquer atraso, reordenação e defasagem;
* `real_atomic` / `ledger_atomic`: com cliente honesto, a prova de entrega e o conteúdo
  estão **na mesma entrada** do ledger; com provedor e mediador honestos, vale também
  a recíproca;
* `ledger_fair_synced`: com as três partes honestas, depois da sincronização
  (*liveness* do ledger) o provedor leu a prova se e só se o cliente leu o conteúdo.

Antes da sincronização a justiça vale só **a prazo**: o adversário pode deixar o
provedor ler a liquidação enquanto o cliente ainda não leu. A garantia é que ambos
leem a mesma entrada, então nenhum dos dois pode ter a sua parte sem que a do outro já
esteja incluída na cadeia (`ledger_fair_prefix`).
-/

namespace DrmFormal.UC.PDPrHH

open DrmFormal.UC DrmFormal.UC.PDPr DrmFormal.ZModHH

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

variable {G : Type} [Group G] [DecidableEq G] {q : ℕ} [NeZero q]
variable {AssetId : Type} [DecidableEq AssetId]
variable (g : G) (catalog : AssetId → G) (corr : Corruption)

/-- Leitores do ledger: as três partes e o público. -/
inductive Reader | party (p : Party) | pub
deriving DecidableEq

/-- Destino de cada saída: saídas de partes e públicas vão para o ledger; o que o
adversário vê da rede, não. -/
def rcptOf : EOut q G AssetId → Option Reader
  | .out p _ => some (.party p)
  | .pub _   => some .pub
  | .leak _  => none

def readers : List Reader :=
  [.party .provider, .party .client, .party .mediator, .pub]

/-- π_HH publicando pelo ledger. -/
noncomputable abbrev realL : Machine (LIn (Input q G AssetId) Reader) (EOut q G AssetId) :=
  (real g catalog corr (q := q) (AssetId := AssetId)).ledger rcptOf readers

/-- O mundo ideal publicando pelo mesmo ledger. -/
noncomputable abbrev idealL : Machine (LIn (Input q G AssetId) Reader) (EOut q G AssetId) :=
  (ideal g catalog corr (q := q) (AssetId := AssetId)).ledger rcptOf readers


/-- **Emulação sobre o ledger imperfeito** (corolário da composição). -/
theorem real_ledger_emulates (hg : orderOf g = q) :
    Emulates (realL (q := q) (AssetId := AssetId) g catalog corr) (idealL (q := q) (AssetId := AssetId) g catalog corr) :=
  emulates_ledger (emulates g catalog corr hg)

/-! ## Segurança para qualquer comportamento do ledger -/

theorem badContent_iff (os : List (EOut q G AssetId)) :
    BadContent g catalog os ↔
      ∃ o ∈ os, ∃ x, o = .out .client (.content x) ∧ ∀ a, HH g x ≠ catalog a := by
  constructor
  · rintro ⟨x, hx, h⟩; exact ⟨_, hx, x, rfl, h⟩
  · rintro ⟨o, ho, x, rfl, h⟩; exact ⟨x, ho, h⟩

theorem badBlame_iff (os : List (EOut q G AssetId)) :
    BadBlame corr os ↔ ∃ o ∈ os, ∃ p b, o = .out p (.failed b) ∧ corr b = false := by
  constructor
  · rintro ⟨p, b, hx, h⟩; exact ⟨_, hx, p, b, rfl, h⟩
  · rintro ⟨o, ho, p, b, rfl, h⟩; exact ⟨p, b, ho, h⟩

/-- **Correção sobre o ledger.** O cliente honesto nunca lê do ledger um conteúdo fora
do catálogo, quaisquer que sejam atrasos, ordem e defasagens. -/
theorem real_ledger_correct (hg : orderOf g = q) :
    SafeOut (realL (q := q) (AssetId := AssetId) g catalog corr) (BadContent g catalog) := by
  have h0 : SafeOut (real g catalog corr (q := q) (AssetId := AssetId)) fun os => ∃ o ∈ os,
      (fun o : EOut q G AssetId => ∃ x, o = .out .client (.content x) ∧ ∀ a, HH g x ≠ catalog a) o :=
    fun s hs i so hso hb => real_correct g catalog corr hg s hs i so hso ((badContent_iff g catalog _).2 hb)
  intro s hs i so hso hb
  exact ledger_safe (rcpt := rcptOf) (rs := readers) _ _ h0 s hs i so hso
    ((badContent_iff g catalog _).1 hb)

/-- **Culpa correta sobre o ledger.** -/
theorem real_ledger_blame_sound (hg : orderOf g = q) :
    SafeOut (realL (q := q) (AssetId := AssetId) g catalog corr) (BadBlame corr) := by
  have h0 : SafeOut (real g catalog corr (q := q) (AssetId := AssetId)) fun os => ∃ o ∈ os,
      (fun o : EOut q G AssetId => ∃ p b, o = .out p (.failed b) ∧ corr b = false) o :=
    fun s hs i so hso hb => real_blame_sound g catalog corr hg s hs i so hso ((badBlame_iff corr _).2 hb)
  intro s hs i so hso hb
  exact ledger_safe (rcpt := rcptOf) (rs := readers) _ _ h0 s hs i so hso
    ((badBlame_iff corr _).1 hb)

/-! ## Atomicidade da liquidação -/

/-- O lote contém a prova de entrega para o provedor. -/
def HasProof (os : List (EOut q G AssetId)) : Prop := EOut.out .provider .proof ∈ os

/-- O lote contém conteúdo para o cliente. -/
def HasContent (os : List (EOut q G AssetId)) : Prop := ∃ x, EOut.out .client (.content x) ∈ os

theorem settleOut_proof {s : RSt q G AssetId} {a : AssetId} {k : ZMod q}
    (_h : HasProof (settleOut g catalog corr s a k)) (hC : corr .client = false)
    (hk : HH g s.c = catalog a * HH g k) : HasContent (settleOut g catalog corr s a k) :=
  ⟨s.c - k, by simp [settleOut, hC, hk]⟩

theorem failOutR_proof (b : Party) : ¬ HasProof (failOutR (q := q) (G := G) (AssetId := AssetId) corr b) := by
  unfold HasProof failOutR; split_ifs <;> simp

/-- Com cliente honesto, toda ativação real que entrega a prova ao provedor entrega, na
mesma ativação, o conteúdo ao cliente. -/
theorem real_step_atomic (hC : corr .client = false) (s : RSt q G AssetId)
    (hs : Inv g catalog corr s) (i : Input q G AssetId) :
    ∀ so ∈ (realStep g catalog corr s i).support, HasProof so.2 → HasContent so.2 := by
  have h5 := hs.2.2.2.2.1 hC
  intro so hso hp
  rcases i with ⟨p, x⟩ | a
  · rcases p <;> rcases x with a | m <;> simp only [realStep] at hso
    all_goals first
      | (rw [PMF.mem_support_pure_iff] at hso; subst hso
         (try split_ifs at hp) <;> simp [HasProof] at hp; done)
      | skip
    · split at hso
      · split_ifs at hso
        · obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hso; simp [HasProof] at hp
        · obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hso; simp [HasProof] at hp
        · rw [PMF.mem_support_pure_iff] at hso; subst hso; simp [HasProof] at hp
      · rw [PMF.mem_support_pure_iff] at hso; subst hso; simp [HasProof] at hp
  · rcases a with _ | a | v | ⟨c, v⟩ | k | _ | k <;> simp only [realStep] at hso <;>
      rw [PMF.mem_support_pure_iff] at hso <;> subst hso
    · -- deliver
      rcases hph : s.phase <;> simp only [hph] at hp <;> (try split_ifs at hp) <;>
        (try simp [HasProof] at hp)
      -- bundleSent, mediador honesto: verificação
      rename_i hM
      unfold verify at hp ⊢
      rcases ha : s.aid with _ | a <;> simp only [ha] at hp ⊢
      · simp [HasProof] at hp
      · split_ifs at hp ⊢ with e1 e2
        · exact absurd hp (failOutR_proof corr _)
        · exact absurd hp (failOutR_proof corr _)
        · simp only [not_not] at e1 e2
          have := (h5 (by simp [RPhase.afterRcpt, hph])).1
          exact settleOut_proof g catalog corr hp hC (by rw [← this, e1, e2])
    all_goals (try (split_ifs at hp <;> simp [HasProof] at hp; done))
    · -- mSettle
      rcases ha : s.aid with _ | a <;> simp only [ha] at hp ⊢
      · simp [HasProof] at hp
      · split_ifs at hp ⊢ with e
        · obtain ⟨-, hph, e1, e2⟩ := e
          have := (h5 (by simp [RPhase.afterRcpt, hph])).1
          exact settleOut_proof g catalog corr hp hC (by rw [← this, e1, e2])
        · simp [HasProof] at hp
    · -- mKey
      rcases ha : s.aid with _ | a <;> simp only [ha] at hp ⊢
      · simp [HasProof] at hp
      · split_ifs at hp ⊢ <;> simp [HasProof] at hp

/-- Com provedor e mediador honestos, toda ativação real que entrega o conteúdo ao
cliente entrega, na mesma ativação, a prova ao provedor. (Com mediador corrompido isso
falha: `mKey` entrega a chave sem liquidar; é o caso coberto pela justiça condicional.) -/
theorem real_step_atomic' (hP : corr .provider = false) (hM : corr .mediator = false)
    (s : RSt q G AssetId) (i : Input q G AssetId) :
    ∀ so ∈ (realStep g catalog corr s i).support, HasContent so.2 → HasProof so.2 := by
  intro so hso ⟨x, hx⟩
  rcases i with ⟨p, y⟩ | a
  · rcases p <;> rcases y with a | m <;> simp only [realStep] at hso
    all_goals first
      | (rw [PMF.mem_support_pure_iff] at hso; subst hso
         (try split_ifs at hx) <;> simp at hx; done)
      | skip
    · split at hso
      · split_ifs at hso
        · obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hso; simp at hx
        · obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hso; simp at hx
        · rw [PMF.mem_support_pure_iff] at hso; subst hso; simp at hx
      · rw [PMF.mem_support_pure_iff] at hso; subst hso; simp at hx
  · rcases a with _ | a | v | ⟨c, v⟩ | k | _ | k <;> simp only [realStep] at hso <;>
      rw [PMF.mem_support_pure_iff] at hso <;> subst hso
    · rcases hph : s.phase <;> simp only [hph, hM] at hx ⊢
      all_goals (try (split_ifs at hx <;> simp at hx; done))
      all_goals (try (simp at hx; done))
      simp only [Bool.false_eq_true, ite_false] at hx ⊢
      unfold verify at hx ⊢
      rcases ha : s.aid with _ | a <;> simp only [ha] at hx ⊢
      · simp at hx
      · split_ifs at hx ⊢ <;> simp [HasProof, settleOut, failOutR, hP] at hx ⊢
    all_goals (try (split_ifs at hx <;> simp at hx; done))
    all_goals (rcases ha : s.aid with _ | a <;> simp [ha, hM] at hx)

/-! ## O ledger preserva a atomicidade -/

/-- Uma entrada do ledger é atômica: tem a prova se e só se tem o conteúdo. -/
def AtomicEntry (e : List (EOut q G AssetId)) : Prop := HasProof e ↔ HasContent e

theorem filter_hasProof (os : List (EOut q G AssetId)) :
    HasProof (os.filter (onLedger rcptOf)) ↔ HasProof os := by
  simp [HasProof, onLedger, rcptOf]

theorem filter_hasContent (os : List (EOut q G AssetId)) :
    HasContent (os.filter (onLedger rcptOf)) ↔ HasContent os := by
  simp [HasContent, onLedger, rcptOf]

/-- **Atomicidade no ledger.** Com as três partes honestas, toda entrada pendente ou
incluída do ledger contém a prova de entrega se e só se contém o conteúdo: o
adversário que controla o ledger não consegue incluir uma sem a outra. -/
theorem ledger_atomic (hg : orderOf g = q) (hP : corr .provider = false)
    (hC : corr .client = false) (hM : corr .mediator = false)
    (cs : (realL (q := q) (AssetId := AssetId) g catalog corr).St) (h : MReach (realL (q := q) (AssetId := AssetId) g catalog corr) cs) :
    ∀ e ∈ cs.1.pending ++ cs.1.chain, AtomicEntry e := by
  refine (ledger_entries _ _ ?_ cs h).2
  intro s hs i so hso
  have hinv := ((stateMap g catalog corr hg).reach hs).1
  unfold AtomicEntry
  rw [filter_hasProof, filter_hasContent]
  exact ⟨real_step_atomic g catalog corr hC s hinv i so hso,
    real_step_atomic' g catalog corr hP hM s i so hso⟩

/-! ## Justiça a prazo -/

theorem part_proof (e : List (EOut q G AssetId)) :
    EOut.out .provider .proof ∈ part rcptOf (.party .provider) e ↔ HasProof e := by
  simp [part, rcptOf, HasProof]

theorem part_content (e : List (EOut q G AssetId)) :
    (∃ x, EOut.out .client (.content x) ∈ part rcptOf (.party .client) e) ↔ HasContent e := by
  simp [part, rcptOf, HasContent]

/-- O provedor leu a prova de entrega. -/
def ProvRead (st : LSt (EOut q G AssetId) Reader) : Prop :=
  EOut.out .provider .proof ∈ delivered rcptOf st (.party .provider)

/-- O cliente leu o conteúdo. -/
def ClientRead (st : LSt (EOut q G AssetId) Reader) : Prop :=
  ∃ x, EOut.out .client (.content x) ∈ delivered rcptOf st (.party .client)

theorem provRead_iff (st : LSt (EOut q G AssetId) Reader) :
    ProvRead st ↔ ∃ e ∈ st.chain.take (st.ptr (.party .provider)), HasProof e := by
  simp only [ProvRead, delivered, List.mem_flatMap, part_proof]

theorem clientRead_iff (st : LSt (EOut q G AssetId) Reader) :
    ClientRead st ↔ ∃ e ∈ st.chain.take (st.ptr (.party .client)), HasContent e := by
  simp only [ClientRead, delivered, List.mem_flatMap, ← part_content]
  constructor
  · rintro ⟨x, e, he, hx⟩; exact ⟨e, he, x, hx⟩
  · rintro ⟨e, he, x, hx⟩; exact ⟨x, e, he, hx⟩

/-- **Justiça a prazo, antes da sincronização.** Com as três partes honestas, se o
provedor já leu a prova, a entrada que a contém, e com ela o conteúdo do cliente, já
está incluída na cadeia; e vice-versa. O que o adversário controla é só **quando** a
outra parte lê. -/
theorem ledger_fair_prefix (hg : orderOf g = q) (hP : corr .provider = false)
    (hC : corr .client = false) (hM : corr .mediator = false)
    (cs : (realL (q := q) (AssetId := AssetId) g catalog corr).St) (h : MReach (realL (q := q) (AssetId := AssetId) g catalog corr) cs) :
    (ProvRead cs.1 → ∃ e ∈ cs.1.chain, HasContent e) ∧
    (ClientRead cs.1 → ∃ e ∈ cs.1.chain, HasProof e) := by
  have hat := ledger_atomic g catalog corr hg hP hC hM cs h
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · obtain ⟨e, he, hp⟩ := (provRead_iff _).1 hr
    have he' := List.mem_of_mem_take he
    exact ⟨e, he', (hat e (List.mem_append_right _ he')).1 hp⟩
  · obtain ⟨e, he, hp⟩ := (clientRead_iff _).1 hr
    have he' := List.mem_of_mem_take he
    exact ⟨e, he', (hat e (List.mem_append_right _ he')).2 hp⟩

/-- **Justiça depois da sincronização.** Com as três partes honestas, num estado
sincronizado (o que o comando `sync`, a *liveness* do ledger, sempre produz), o provedor
leu a prova de entrega se e só se o cliente leu o conteúdo. -/
theorem ledger_fair_synced (hg : orderOf g = q) (hP : corr .provider = false)
    (hC : corr .client = false) (hM : corr .mediator = false)
    (cs : (realL (q := q) (AssetId := AssetId) g catalog corr).St) (h : MReach (realL (q := q) (AssetId := AssetId) g catalog corr) cs)
    (hs : Synced readers cs.1) : ProvRead cs.1 ↔ ClientRead cs.1 := by
  have hat := ledger_atomic g catalog corr hg hP hC hM cs h
  rw [provRead_iff, clientRead_iff, hs.2 _ (by simp [readers]), hs.2 _ (by simp [readers]),
    List.take_length]
  constructor
  · rintro ⟨e, he, hp⟩; exact ⟨e, he, (hat e (List.mem_append_right _ he)).1 hp⟩
  · rintro ⟨e, he, hp⟩; exact ⟨e, he, (hat e (List.mem_append_right _ he)).2 hp⟩

/-- Depois de um `sync`, o estado é sincronizado: a justiça vale incondicionalmente. -/
theorem ledger_fair_after_sync (hg : orderOf g = q) (hP : corr .provider = false)
    (hC : corr .client = false) (hM : corr .mediator = false)
    (cs : (realL (q := q) (AssetId := AssetId) g catalog corr).St) (h : MReach (realL (q := q) (AssetId := AssetId) g catalog corr) cs)
    (so : (realL (q := q) (AssetId := AssetId) g catalog corr).St × List (EOut q G AssetId))
    (hso : so ∈ ((realL (q := q) (AssetId := AssetId) g catalog corr).step cs (.inr .sync)).support) :
    ProvRead so.1.1 ↔ ClientRead so.1.1 := by
  have hr : MReach (realL (q := q) (AssetId := AssetId) g catalog corr) so.1 := .step _ so h hso
  obtain ⟨c, s⟩ := cs
  obtain rfl := mem_ledger_inr hso
  exact ledger_fair_synced g catalog corr hg hP hC hM _ hr (sync_synced rcptOf readers c)

end DrmFormal.UC.PDPrHH
