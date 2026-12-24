import DrmFormal.UC.PDPrHHCommAdv
import DrmFormal.UC.PDPrHHCommParty
import DrmFormal.UC.PDPrHHPres

/-! # Teorema principal: π_HH emula F_PDPr para todo padrão de corrupção -/

namespace DrmFormal.UC.PDPrHH

open DrmFormal.UC DrmFormal.UC.PDPr DrmFormal.ZModHH

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [DecidableEq G] {q : ℕ} [NeZero q]
variable {AssetId : Type} [DecidableEq AssetId]
variable (g : G) (catalog : AssetId → G) (corr : Corruption)

/-! ## Teorema principal -/

theorem comm (hg : orderOf g = q) (s : RSt q G AssetId)
    (hs : Inv g catalog corr s) (i : Input q G AssetId) :
    (realStep g catalog corr s i).map (Prod.map (fmap corr) id)
      = (ideal g catalog corr).step (fmap corr s) i := by
  rcases i with ⟨p, x⟩ | a
  · exact comm_party g catalog corr hg s hs p x
  · exact comm_adv g catalog corr hg s hs a

/-- O mapa de estados real → ideal. -/
noncomputable def stateMap (hg : orderOf g = q) :
    StateMap (real g catalog corr (q := q) (AssetId := AssetId)) (ideal g catalog corr) where
  f := fmap corr
  Inv := Inv g catalog corr
  init := by
    simp only [real, ideal, idealWorld, fmap, fF, fS, Fph, Fcontent, Fpdpr, sim]
    split_ifs <;> rfl
  invInit := by simp [Inv, real, RPhase.afterCt, RPhase.afterRcpt]
  comm := comm g catalog corr hg
  pres := pres g catalog corr hg

/-- **Teorema.** Para todo padrão de corrupção estática, o protocolo π_HH no
modelo híbrido (`F_SC`, `F_SIG`, ledger) emula perfeitamente `F_PDPr`: para todo
ambiente e todo horizonte, a distribuição do bit de saída é a mesma nos dois mundos. -/
theorem emulates (hg : orderOf g = q) :
    Emulates (real g catalog corr (q := q) (AssetId := AssetId)) (ideal g catalog corr) :=
  emulates_of_stateMap (stateMap g catalog corr hg)

/-! ### Casos particulares -/

def honestAll : Corruption := fun _ => false
def only (p : Party) : Corruption := fun p' => decide (p' = p)

theorem emulates_honest (hg : orderOf g = q) :
    Emulates (real g catalog honestAll (q := q) (AssetId := AssetId)) (ideal g catalog honestAll) :=
  emulates g catalog _ hg

theorem emulates_corrupt_provider (hg : orderOf g = q) :
    Emulates (real g catalog (only .provider) (q := q) (AssetId := AssetId))
      (ideal g catalog (only .provider)) :=
  emulates g catalog _ hg

theorem emulates_corrupt_client (hg : orderOf g = q) :
    Emulates (real g catalog (only .client) (q := q) (AssetId := AssetId))
      (ideal g catalog (only .client)) :=
  emulates g catalog _ hg

theorem emulates_corrupt_mediator (hg : orderOf g = q) :
    Emulates (real g catalog (only .mediator) (q := q) (AssetId := AssetId))
      (ideal g catalog (only .mediator)) :=
  emulates g catalog _ hg

end DrmFormal.UC.PDPrHH
