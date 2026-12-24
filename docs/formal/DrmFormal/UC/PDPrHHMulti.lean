import DrmFormal.UC.PDPrHHSingle
import DrmFormal.UC.MultiSession

/-!
# PDPr-HH com várias sessões

Corolário de `StateMap.multi`: qualquer família de sessões PDPr-HH em paralelo,
cada uma com o seu padrão de corrupção (no máximo uma parte corrompida por sessão),
emula perfeitamente a família correspondente de mundos ideais. O ambiente coordena
todas as sessões e vê todas as saídas.

Sessões independentes correspondem, no protocolo, a duas exigências do artigo
revisado: as chaves `k` são sorteadas por sessão e nunca reutilizadas (gap de
reuso de chave), e as assinaturas incluem o identificador de sessão `sid`, de modo
que um recibo de uma sessão não vale em outra (gap de replay). No modelo, cada
sessão tem o seu próprio registro de assinaturas.
-/

namespace DrmFormal.UC.PDPrHH

open DrmFormal.UC DrmFormal.UC.PDPr DrmFormal.ZModHH

variable {G : Type} [Group G] [DecidableEq G] {q : ℕ} [NeZero q]
variable {AssetId : Type} [DecidableEq AssetId]
variable (g : G) (catalog : AssetId → G)

theorem emulates_multi_session {Sid : Type} [DecidableEq Sid] (hg : orderOf g = q)
    (corr : Sid → Corruption) (hc : ∀ j, AtMostOne (corr j)) :
    Emulates (Machine.multi fun j => real g catalog (corr j) (q := q) (AssetId := AssetId))
      (Machine.multi fun j => ideal g catalog (corr j)) :=
  emulates_multi fun j => stateMap g catalog (corr j) hg (hc j)

end DrmFormal.UC.PDPrHH
