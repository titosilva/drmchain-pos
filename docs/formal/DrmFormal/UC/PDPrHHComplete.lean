import DrmFormal.UC.PDPrHHNegative

/-!
# Completude (liveness) do protocolo real

As garantias de segurança seriam vazias se o protocolo nunca entregasse nada. Aqui
mostramos que, **com todas as partes honestas** e uma rede que entrega as mensagens,
a execução honesta termina **com probabilidade 1** com o cliente recebendo
exatamente o ativo `m` do catálogo e o provedor recebendo a prova de entrega.

O ambiente `Zgood` pede o ativo `a`, provisiona `m` com `HH(m) = HH_a`, entrega as
mensagens e aposta `1` se viu as duas saídas.
-/

namespace DrmFormal.UC.PDPrHH

open DrmFormal.UC DrmFormal.UC.PDPr DrmFormal.ZModHH

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [DecidableEq G] {q : ℕ} [NeZero q]
variable {AssetId : Type} [DecidableEq AssetId]
variable (g : G) (catalog : AssetId → G)

section

variable (m : ZMod q) (a : AssetId)

/-- Sequência honesta: pedido, entrega, provisão e três entregas. -/
def goodInputs : ℕ → Input q G AssetId
  | 0 => .party .client (.request a)
  | 2 => .party .provider (.provision m)
  | _ => .adv .deliver

def isContentM : EOut q G AssetId → Bool
  | .out .client (.content x) => decide (x = m)
  | _ => false

def isProof : EOut q G AssetId → Bool
  | .out .provider .proof => true
  | _ => false

/-- O ambiente vê `content m` no cliente e `proof` no provedor. -/
noncomputable def Zgood : Env (Input q G AssetId) (EOut q G AssetId) where
  St      := ℕ × Bool × Bool
  init    := (0, false, false)
  next    := fun z => PMF.pure (goodInputs m a z.1, (z.1 + 1, z.2))
  observe := fun z os =>
    (z.1, z.2.1 || os.any (isContentM m), z.2.2 || os.any isProof)
  guess   := fun z => z.2.1 && z.2.2

end

/-- **Completude.** Com todas as partes honestas, após as seis ativações da execução
honesta, o cliente recebeu exatamente `m` e o provedor recebeu a prova, com
probabilidade 1. -/
theorem real_complete (hg : orderOf g = q) (m : ZMod q) (a : AssetId) (hcat : catalog a = HH g m) :
    output (real g catalog honestAll (q := q) (AssetId := AssetId)) (Zgood m a) 6 =
      PMF.pure true := by
  have hadd := HH_add g hg
  simp [hadd, output, exec, Zgood, goodInputs, real, realStep, honestAll, hcat, verify,
    settleOut, isContentM, isProof, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

end DrmFormal.UC.PDPrHH
