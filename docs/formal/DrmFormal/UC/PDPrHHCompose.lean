import DrmFormal.UC.PDPrHHMulti
import DrmFormal.UC.Composition

/-!
# π_HH como sub-rotina de um protocolo maior

Pelo teorema de composição, **qualquer** protocolo de nível superior (contexto) que
use sessões do PDPr, como a camada de pagamentos ou o consenso do DRMChain, pode
usar π_HH no lugar do mundo ideal `IDEAL(F_PDPr, S)`. Basta que faça um número
limitado de chamadas por ativação. As garantias provadas para o contexto com a
funcionalidade ideal continuam valendo com o protocolo real.
-/

namespace DrmFormal.UC.PDPrHH

open DrmFormal.UC DrmFormal.UC.PDPr DrmFormal.ZModHH

variable {G : Type} [Group G] [DecidableEq G] {q : ℕ} [NeZero q]
variable {AssetId : Type} [DecidableEq AssetId]
variable (g : G) (catalog : AssetId → G)

instance : Inhabited (Input q G AssetId) := ⟨.adv .deliver⟩

/-- **Composição com um protocolo maior, várias sessões.** -/
theorem emulates_in_context {Sid : Type} [DecidableEq Sid] [Inhabited Sid]
    (hg : orderOf g = q) (corr : Sid → PDPr.Corruption) {I O : Type}
    (C : Context I O (Sid × Input q G AssetId) (Sid × EOut q G AssetId)) (B : ℕ)
    (hB : ∀ c i, ∀ r ∈ (C.pre c i).support, r.2.2.length ≤ B) :
    Emulates (compose C (Machine.multi fun j => real g catalog (corr j) (q := q) (AssetId := AssetId)))
      (compose C (Machine.multi fun j => ideal g catalog (corr j))) :=
  emulates_compose (emulates_multi_session g catalog hg corr) C B hB

end DrmFormal.UC.PDPrHH
