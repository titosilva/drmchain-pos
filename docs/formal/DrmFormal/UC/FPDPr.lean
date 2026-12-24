import DrmFormal.UC.Basic

/-!
# Funcionalidade ideal `F_PDPr`

Redesenho do modelo ideal de `docs/diagrams/ideal-model-seq.drawio`, já com as
decisões que a análise do artigo forçou:

| Decisão | Escolha em `F_PDPr` |
|---|---|
| Quem gera `k` | ninguém: no ideal não existe chave, só o conteúdo; `k` é detalhe do protocolo real |
| O que vaza ao adversário | o id do ativo pedido (e, portanto, `|m|` e `HH(m)`, que são públicos via catálogo) |
| Conteúdo inválido | provedor honesto não consegue provisioná-lo; provedor corrompido causa falha *com culpa atribuída a ele* |
| Abort | só uma parte **corrompida** pode abortar, e a culpa recai sobre ela (abort identificável) |
| Entrega | atômica: a prova para P e o conteúdo para C saem na mesma ativação |
| Mediador corrompido | pode reter (não liberar), dar prova sem conteúdo ou conteúdo sem prova, mas **não aprende `m`** |
| Provedor e cliente corrompidos | o adversário pode liquidar sem conteúdo (`forceSettle`): não há parte honesta a proteger |
| Prova de entrega | saída explícita `proof` para P, e `settled` pública (ledger) |

Uma sessão por instância. Várias sessões virão por composição paralela.
-/

namespace DrmFormal.UC.PDPr

set_option linter.unusedTactic false

inductive Party | provider | client | mediator
deriving DecidableEq, Repr

/-- Corrupção estática. -/
abbrev Corruption := Party → Bool

/-- Setup público: o catálogo registra `HH(F)` por id de ativo, e `tag` é `HH`. -/
structure Params (Asset AssetId Tag : Type) where
  catalog : AssetId → Tag
  tag     : Asset → Tag

inductive Phase | idle | requested | provisioned | done
deriving DecidableEq, Repr

structure St (Asset AssetId : Type) where
  phase       : Phase := .idle
  aid         : Option AssetId := none
  content     : Option Asset := none
  pHasProof   : Bool := false
  cHasContent : Bool := false
  blamed      : Option Party := none

/-- Entradas das partes (vindas do ambiente para partes honestas, ou do
adversário para partes corrompidas, já que o adversário é dummy). -/
inductive PartyIn (Asset AssetId : Type)
  | request   (aid : AssetId)   -- de C
  | provision (m : Asset)       -- de P

/-- Entradas da interface do adversário (agendamento e desvios permitidos). -/
inductive AdvIn
  | release
  | abort (blamed : Party)
  | proofOnly
  | contentOnly
  /-- Liquidação sem conteúdo. Só é permitida quando provedor **e** cliente estão
  corrompidos: aí não há parte honesta cuja garantia dependa do conteúdo. -/
  | forceSettle

inductive In (Asset AssetId : Type)
  | party (p : Party) (x : PartyIn Asset AssetId)
  | adv   (x : AdvIn)

inductive Dest | party (p : Party) | adv | pub
deriving DecidableEq

inductive Payload (Asset AssetId : Type)
  | proof
  | content     (m : Asset)
  | settled
  | failed      (blamed : Party)
  | requested   (aid : AssetId)
  | provisioned (aid : AssetId)

structure Out (Asset AssetId : Type) where
  dest : Dest
  msg  : Payload Asset AssetId

variable {Asset AssetId Tag : Type} [DecidableEq Tag]

/-- Saída para a parte `p`: se `p` está corrompida, vai para o adversário. -/
def send (corr : Corruption) (p : Party) (x : Payload Asset AssetId) : Out Asset AssetId :=
  if corr p then ⟨.adv, x⟩ else ⟨.party p, x⟩

/-- Falha com culpa de `b`: as partes honestas ficam sabendo, e a falha é pública. -/
def failOut (corr : Corruption) (b : Party) : List (Out Asset AssetId) :=
  [send corr .provider (.failed b), send corr .client (.failed b), ⟨.pub, .failed b⟩]

/-- Transição de `F_PDPr`. -/
def step (P : Params Asset AssetId Tag) (corr : Corruption)
    (s : St Asset AssetId) : In Asset AssetId → St Asset AssetId × List (Out Asset AssetId)
  | .party .client (.request a) =>
      if s.phase = .idle then
        ({ s with phase := .requested, aid := some a }, [⟨.adv, .requested a⟩])
      else (s, [])
  | .party .provider (.provision m) =>
      match s.phase, s.aid with
      | .requested, some a =>
          if P.tag m = P.catalog a then
            ({ s with phase := .provisioned, content := some m }, [⟨.adv, .provisioned a⟩])
          else if corr .provider then
            ({ s with phase := .done, blamed := some .provider }, failOut corr .provider)
          else (s, [])
      | _, _ => (s, [])
  | .adv .release =>
      match s.phase, s.content with
      | .provisioned, some m =>
          ({ s with phase := .done, pHasProof := true, cHasContent := true },
           [send corr .provider .proof, send corr .client (.content m), ⟨.pub, .settled⟩])
      | _, _ => (s, [])
  | .adv (.abort b) =>
      if (s.phase = .requested ∨ s.phase = .provisioned) ∧ corr b then
        ({ s with phase := .done, blamed := some b }, failOut corr b)
      else (s, [])
  | .adv .proofOnly =>
      if s.phase = .provisioned ∧ corr .mediator then
        ({ s with pHasProof := true }, [send corr .provider .proof])
      else (s, [])
  | .adv .contentOnly =>
      match s.phase, s.content with
      | .provisioned, some m =>
          if corr .mediator then
            ({ s with cHasContent := true }, [send corr .client (.content m)])
          else (s, [])
      | _, _ => (s, [])
  | .adv .forceSettle =>
      if (s.phase = .requested ∨ s.phase = .provisioned) ∧ corr .provider ∧ corr .client then
        ({ s with phase := .done }, [⟨.pub, .settled⟩])
      else (s, [])
  | _ => (s, [])

/-- `F_PDPr` como máquina do framework. -/
noncomputable def F (P : Params Asset AssetId Tag) (corr : Corruption) :
    Machine (In Asset AssetId) (Out Asset AssetId) :=
  Machine.ofDet {} (step P corr)

/-- Estados alcançáveis. -/
abbrev Reachable (P : Params Asset AssetId Tag) (corr : Corruption) :=
  Reach (step P corr) ({} : St Asset AssetId)

/-! ## Propriedades da funcionalidade ideal

Estas são as garantias que o protocolo real herdará quando provarmos que ele
emula `F_PDPr`. -/

/-- **Justiça**: com mediador honesto, o provedor tem prova de entrega se e só
se o cliente recebeu o conteúdo. -/
theorem fair (P : Params Asset AssetId Tag) (corr : Corruption)
    (hM : corr .mediator = false) {s : St Asset AssetId} (h : Reachable P corr s) :
    s.pHasProof = s.cHasContent := by
  induction h with
  | init => rfl
  | step i _ ih =>
    rcases i with ⟨p, x⟩ | x
    · rcases p <;> rcases x <;> simp only [step] <;>
        (try split) <;> (try split_ifs) <;> (try split) <;> (try split_ifs) <;> simp_all
    · rcases x <;> simp only [step] <;>
        (try split) <;> (try split_ifs) <;> simp_all

/-- Invariante de correção: o conteúdo registrado sempre confere com o catálogo,
e o cliente só tem conteúdo se houver conteúdo registrado. -/
theorem content_valid (P : Params Asset AssetId Tag) (corr : Corruption)
    {s : St Asset AssetId} (h : Reachable P corr s) :
    (∀ m, s.content = some m → ∃ a, s.aid = some a ∧ P.tag m = P.catalog a) ∧
    (s.cHasContent = true → s.content.isSome) ∧
    (s.phase = .idle → s.content = none) := by
  induction h with
  | init => simp
  | step i _ ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    rcases i with ⟨p, x⟩ | x
    · rcases p <;> rcases x <;> simp only [step] <;>
        (try split) <;> (try split_ifs) <;> (try split) <;> (try split_ifs) <;> simp_all
    · rcases x <;> simp only [step] <;>
        (try split) <;> (try split_ifs) <;> simp_all

/-- **Correção**: o que o cliente recebe é o ativo do catálogo que ele pediu. -/
theorem correct (P : Params Asset AssetId Tag) (corr : Corruption)
    {s : St Asset AssetId} (h : Reachable P corr s) (hc : s.cHasContent = true) :
    ∃ m a, s.content = some m ∧ s.aid = some a ∧ P.tag m = P.catalog a := by
  obtain ⟨h1, h2, -⟩ := content_valid P corr h
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (h2 hc)
  obtain ⟨a, ha, ht⟩ := h1 m hm
  exact ⟨m, a, hm, ha, ht⟩

/-- **Culpa correta**: só uma parte corrompida pode ser culpada. Em particular,
um cliente desonesto não consegue fazer culpar um provedor honesto (o griefing
contra a reputação do artigo fica impossível no ideal). -/
theorem blame_sound (P : Params Asset AssetId Tag) (corr : Corruption)
    {s : St Asset AssetId} (h : Reachable P corr s) {b : Party}
    (hb : s.blamed = some b) : corr b = true := by
  induction h generalizing b with
  | init => simp at hb
  | step i _ ih =>
    rcases i with ⟨p, x⟩ | x
    · rcases p <;> rcases x <;> simp only [step] at hb <;>
        (try split at hb) <;> (try split_ifs at hb) <;> (try split at hb) <;>
        (try split_ifs at hb) <;> simp_all
    · rcases x <;> simp only [step] at hb <;>
        (try split at hb) <;> (try split_ifs at hb) <;> simp_all

/-- **Sigilo do ativo**: se o cliente é honesto, nenhuma mensagem para o
adversário carrega o conteúdo, mesmo com provedor e mediador corrompidos. -/
theorem confidential (P : Params Asset AssetId Tag) (corr : Corruption)
    (hC : corr .client = false) (s : St Asset AssetId) (i : In Asset AssetId)
    (o : Out Asset AssetId) (ho : o ∈ (step P corr s i).2) (m : Asset) :
    ¬ (o.dest = .adv ∧ o.msg = .content m) := by
  rintro ⟨hd, hm⟩
  obtain ⟨d, msg⟩ := o
  simp only at hd hm
  subst hd hm
  rcases i with ⟨p, x⟩ | x
  · rcases p <;> rcases x <;> simp only [step, failOut, send] at ho <;>
      (try split at ho) <;> (try split_ifs at ho) <;> (try split at ho) <;>
      (try split_ifs at ho) <;> simp_all
  · rcases x <;> simp only [step, send, failOut] at ho <;>
      (try split at ho) <;> (try split_ifs at ho) <;> (try split_ifs at ho) <;> simp_all

/-- O conteúdo registrado só muda com `provision`. -/
theorem content_step (P : Params Asset AssetId Tag) (corr : Corruption)
    (s : St Asset AssetId) (i : In Asset AssetId) :
    (step P corr s i).1.content = s.content ∨
      ∃ m, i = .party .provider (.provision m) ∧ (step P corr s i).1.content = some m := by
  rcases i with ⟨p, x⟩ | x
  · rcases p <;> rcases x with a | m <;> simp only [step] <;>
      (try split) <;> (try split_ifs) <;> simp_all
  · rcases x <;> simp only [step] <;> (try split) <;> (try split_ifs) <;> simp_all

/-- Toda entrega de conteúdo ao cliente (honesto ou, via adversário, corrompido)
é exatamente o conteúdo registrado. -/
theorem out_content (P : Params Asset AssetId Tag) (corr : Corruption)
    (s : St Asset AssetId) (i : In Asset AssetId) (o : Out Asset AssetId)
    (ho : o ∈ (step P corr s i).2) (x : Asset) (hx : o.msg = .content x) :
    s.content = some x := by
  obtain ⟨d, msg⟩ := o
  simp only at hx
  subst hx
  rcases i with ⟨p, y⟩ | y
  · rcases p <;> rcases y <;> simp only [step, failOut, send] at ho <;>
      (try split at ho) <;> (try split_ifs at ho) <;> (try split at ho) <;>
      (try split_ifs at ho) <;> simp_all
  · rcases y <;> simp only [step, send, failOut] at ho <;>
      (try split at ho) <;> (try split_ifs at ho) <;> (try split_ifs at ho) <;> simp_all

/-- Toda notificação de falha de `F` culpa uma parte corrompida. -/
theorem out_failed (P : Params Asset AssetId Tag) (corr : Corruption)
    (s : St Asset AssetId) (i : In Asset AssetId) (o : Out Asset AssetId)
    (ho : o ∈ (step P corr s i).2) (b : Party) (hb : o.msg = .failed b) : corr b = true := by
  obtain ⟨d, msg⟩ := o
  simp only at hb
  subst hb
  rcases i with ⟨p, y⟩ | y
  · rcases p <;> rcases y <;> simp only [step, failOut, send] at ho <;>
      (try split at ho) <;> (try split_ifs at ho) <;> (try split at ho) <;>
      (try split_ifs at ho) <;> first | (simp_all; done) | aesop
  · rcases y <;> simp only [step, send, failOut] at ho <;>
      (try split at ho) <;> (try split_ifs at ho) <;> (try split_ifs at ho) <;> first | (simp_all; done) | aesop

end DrmFormal.UC.PDPr
