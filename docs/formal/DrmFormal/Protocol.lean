import DrmFormal.HomHash

/-!
# HH-PDPR: fluxo de mensagens, justiça (fairness), atribuição de culpa e vínculo

Fluxo de `hh-pdpr-seq.drawio`:

1. C → P : request
2. P → C : `E = K + F`
3. C → P : `HH(E), Sign_C(HH(E))`       ← recibo
4. P → M : `Sign_C(HH(E)), K`
5. M     : verifica `HH(E) = HH(K)·HH(F)`
6. M → C : `K`
7. C     : decifra

Os teoremas abaixo dizem o que esse fluxo garante e o que não garante.
-/

namespace DrmFormal.Protocol
open DrmFormal.HomHash

/-! ## 1. GAP: o protocolo não é justo (fair exchange)

O recibo do cliente sai no passo 3, antes de qualquer garantia sobre `K`.
O passo 4 depende só da vontade do provedor. -/

structure St where
  clientHasE     : Bool := false
  provHasReceipt : Bool := false
  medHasReq      : Bool := false
  clientHasK     : Bool := false
  /-- Usado só na versão corrigida: atestado de entrega emitido por M. -/
  provHasProof   : Bool := false
deriving Repr, DecidableEq

def init : St := {}

/-- Passos do diagrama. `provForward` é o único passo que só o provedor executa
*depois* de já ter o recibo. -/
inductive Step : St → St → Prop
  | sendE         (s) : Step s { s with clientHasE := true }
  | clientReceipt (s) : s.clientHasE = true → Step s { s with provHasReceipt := true }
  | provForward   (s) : s.provHasReceipt = true → Step s { s with medHasReq := true }
  | medRelease    (s) : s.medHasReq = true → Step s { s with clientHasK := true }

/-- Os mesmos passos, menos o `provForward` (o provedor para de colaborar). -/
inductive StepNoProv : St → St → Prop
  | sendE         (s) : StepNoProv s { s with clientHasE := true }
  | clientReceipt (s) : s.clientHasE = true → StepNoProv s { s with provHasReceipt := true }
  | medRelease    (s) : s.medHasReq = true → StepNoProv s { s with clientHasK := true }

inductive Star {α} (R : α → α → Prop) : α → α → Prop
  | refl (a) : Star R a a
  | tail {a b c} : Star R a b → R b c → Star R a c

/-- Se M ainda não recebeu o pedido e o provedor não encaminha, o cliente nunca
recebe `K`. -/
theorem noProv_keeps_client_without_key {s t : St}
    (hm : s.medHasReq = false) (hk : s.clientHasK = false)
    (h : Star StepNoProv s t) : t.medHasReq = false ∧ t.clientHasK = false := by
  induction h with
  | refl => exact ⟨hm, hk⟩
  | tail _ st ih =>
    cases st with
    | sendE => exact ih
    | clientReceipt => exact ih
    | medRelease h' => rw [ih.1] at h'; cases h'

/-- **Teorema (injustiça)**: existe um estado alcançável em que o provedor já tem o
recibo do cliente e, se o provedor parar ali, o cliente nunca recebe `K`. -/
theorem gap_unfair :
    ∃ s, Star Step init s ∧ s.provHasReceipt = true ∧
      ∀ t, Star StepNoProv s t → t.clientHasK = false := by
  let s1 : St := { init with clientHasE := true }
  let s2 : St := { s1 with provHasReceipt := true }
  refine ⟨s2, ?_, rfl, fun t ht => (noProv_keeps_client_without_key rfl rfl ht).2⟩
  exact .tail (.tail (.refl _) (Step.sendE init)) (Step.clientReceipt s1 rfl)

/-! ### Correção proposta

A prova de entrega que o provedor recebe é um atestado *do mediador*, emitido no
mesmo passo atômico em que M libera `K`. O recibo do cliente vira só um insumo da
verificação, sem valor como prova. -/

inductive StepFixed : St → St → Prop
  | sendE         (s) : StepFixed s { s with clientHasE := true }
  | clientReceipt (s) : s.clientHasE = true → StepFixed s { s with provHasReceipt := true }
  | provForward   (s) : s.provHasReceipt = true → StepFixed s { s with medHasReq := true }
  | medRelease    (s) : s.medHasReq = true →
      StepFixed s { s with clientHasK := true, provHasProof := true }

/-- **Teorema (justiça da versão corrigida)**: em todo estado alcançável, se o
provedor tem prova de entrega, o cliente tem `K`. (Supõe M honesto e o envio
M→C confiável, que é o que torna `medRelease` atômico.) -/
theorem fixed_fair {s : St} (h : Star StepFixed init s) :
    s.provHasProof = true → s.clientHasK = true := by
  induction h with
  | refl => intro h; cases h
  | tail _ st ih =>
    cases st with
    | sendE => exact ih
    | clientReceipt => exact ih
    | provForward => exact ih
    | medRelease => intro _; rfl

/-! ## 2. GAP: M não consegue atribuir culpa (sem não-repúdio de origem)

O provedor nunca assina o que enviou. O mediador só vê
`(HH(E) assinado pelo cliente, K, HH(F))`. -/

variable (P : Params)

inductive Party | provider | client
deriving DecidableEq, Repr

/-- Visão do mediador. -/
structure View where
  signedHE : Int
  key      : Int
  hF       : Int
deriving DecidableEq

/-- Cenário A: provedor honesto (`E = K + F`); o cliente mente e assina `HH(E + 1)`. -/
def viewA (K F : Int) : View := ⟨hh P (K + F + 1), K, hh P F⟩
/-- Cenário B: o provedor trapaceia (`E' = K + F + 1`); o cliente assina `HH(E')` honestamente. -/
def viewB (K F : Int) : View := ⟨hh P ((K + F) + 1), K, hh P F⟩

theorem views_equal (K F : Int) : viewA P K F = viewB P K F := rfl

/-- **Teorema**: nenhuma regra de julgamento do mediador acerta o culpado nos
dois cenários. Logo uma disputa "o arquivo veio errado" não tem solução. -/
theorem gap_no_blame :
    ¬ ∃ judge : View → Party,
        (∀ K F, judge (viewA P K F) = .client) ∧ (∀ K F, judge (viewB P K F) = .provider) := by
  rintro ⟨j, hA, hB⟩
  have h1 := hA 0 0
  rw [views_equal, hB] at h1
  cases h1

/-! ## 3. GAP: o recibo não amarra sessão nem conteúdo

O recibo é `Sign_C(HH(E))`: não tem id de requisição `r`, id do arquivo,
id do provedor nem timestamp. -/

structure Receipt where
  signer : Party
  hE     : Int

/-- Aceitação pelo mediador para a requisição `r`, alegando o arquivo de hash `hF`. -/
def accepts (_r : Nat) (rc : Receipt) (K hF : Int) : Prop :=
  rc.signer = .client ∧ mediatorCheck P rc.hE (hh P K) hF

/-- **Replay**: um recibo aceito numa sessão é aceito em qualquer outra. O provedor
reivindica `n` entregas com um único download. -/
theorem gap_replay (r₁ r₂ : Nat) (rc : Receipt) (K hF : Int) :
    accepts P r₁ rc K hF → accepts P r₂ rc K hF := id

/-- **Troca de conteúdo**: como o one-time pad não compromete com o texto claro, o
recibo de *um* `E` serve para *qualquer* arquivo `F₂` do catálogo. O provedor
calcula `K' = E - F₂` e o mediador aceita a entrega de `F₂` (que pode ser mais
caro, ou não ser o que o cliente pediu). O cliente de fato decifra `F₂`.
Correção: o cliente assina `(r, fileId, provedor, HH(E))` e M confere `HH(F_fileId)`. -/
theorem gap_content_substitution (E F₂ : Int) (h0 : 0 ≤ F₂) (h1 : F₂ < P.q) :
    let K' := E - F₂
    accepts P 0 ⟨.client, hh P E⟩ K' (hh P F₂) ∧ decMod P E K' = F₂ := by
  intro K'
  have hc : mediatorCheck P (hh P E) (hh P K') (hh P F₂) := by
    have : E = K' + F₂ := by simp [K']
    rw [this]; exact completeness P K' F₂
  exact ⟨⟨rfl, hc⟩, soundness_exact P E K' F₂ h0 h1 hc⟩

end DrmFormal.Protocol
