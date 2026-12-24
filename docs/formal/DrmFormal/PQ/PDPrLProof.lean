import DrmFormal.PQ.PDPrLCommAdv
import DrmFormal.PQ.PDPrLCommParty
import DrmFormal.PQ.PDPrLPres

/-!
# Teorema principal do PDPr pós-quântico (provedor honesto)

Para os quatro padrões de corrupção com provedor honesto (nenhum, `C`, `M`, `C+M`):

  `dist₁ (output real Z n) (output ideal Z n) ≤ 2·Pr[Bad] + n·δ`

onde `δ` é o erro do *noise flooding* e `Bad` é o evento em que o mediador corrompido
libera uma chave `k' ≠ k` que passa nas checagens; `bad_kernel` mostra que esse evento
entrega um vetor curto não nulo no núcleo de `H` (no reticulado, uma solução SIS).
-/

namespace DrmFormal.PQ.PDPrL

open DrmFormal.UC DrmFormal.UC.PDPr

set_option linter.unusedSectionVars false

variable {D R : Type} [AddCommGroup D] [AddCommGroup R] [DecidableEq D] [DecidableEq R]
variable {AssetId : Type} [DecidableEq AssetId]
variable (S : Scheme D R) (catalog : AssetId → R) (corr : Corruption)

theorem invInit : Inv S catalog corr ({} : RSt D R AssetId) := by
  refine ⟨fun _ => rfl, fun h => absurd rfl h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [RPhase.afterCt, RPhase.afterRcpt]

theorem fmap_init : fmap corr ({} : RSt D R AssetId) = (ideal S catalog corr).init := by
  simp only [fmap, fF, fS, Fph, Fcontent, ideal, idealWorld, Fpdpr, sim]
  congr 1 <;> simp

/-- Mapa de estados aproximado do híbrido para o mundo ideal. -/
noncomputable def approxMap {δ : ENNReal} (hS : S.Good δ) (hP : corr .provider = false) :
    ApproxStateMap δ (hyb S catalog corr) (ideal S catalog corr) where
  f       := fmap corr
  Inv     := Inv S catalog corr
  init    := fmap_init S catalog corr
  invInit := invInit S catalog corr
  comm    := by
    intro s hs i
    rcases i with ⟨p, x⟩ | a
    · exact comm_party S catalog corr hS hP s hs p x
    · show dist₁ ((rstep S catalog corr true s (.adv a)).map (Prod.map (fmap corr) id)) _ ≤ δ
      rw [comm_adv S catalog corr hS hP s hs a]; exact (dist₁_self _).le.trans bot_le
  pres    := fun s hs i => pres S catalog corr hS hP s hs i

/-- O híbrido emula aproximadamente o ideal, com erro `n·δ`. -/
theorem hyb_aemulates {δ : ENNReal} (hS : S.Good δ) (hP : corr .provider = false) :
    AEmulates (fun n => n * δ) (hyb S catalog corr) (ideal S catalog corr) :=
  aemulates_of_approxStateMap (approxMap S catalog corr hS hP)

/-- **Teorema principal (PQ).** Para todo ambiente `Z` e horizonte `n`, com provedor
honesto, a distância entre o protocolo real e o mundo ideal é no máximo
`2·Pr[Bad] + n·δ`. -/
theorem real_close_ideal {δ : ENNReal} (hS : S.Good δ) (hP : corr .provider = false)
    (Z : Env (Input D R AssetId) (EOut D R AssetId)) (n : ℕ) :
    dist₁ (output (real S catalog corr) Z n) (output (ideal S catalog corr) Z n) ≤
      2 * pBad (real S catalog corr) (Bad S catalog corr) Z n {} Z.init + n * δ := by
  have h1 := until_bad (real S catalog corr) (rstep S catalog corr true) (Bad S catalog corr)
    (fun s i h => step_eq_of_not_bad S catalog corr s i h) Z n {} Z.init
  have h2 := hyb_aemulates S catalog corr hS hP Z n
  exact (dist₁_triangle _ (output (hyb S catalog corr) Z n) _).trans (add_le_add h1 h2)

/-- **Redução do evento ruim.** Num estado alcançável, o evento ruim entrega
`v = k - k'` não nulo, com `H v = 0` e `k, k'` ambos aceitos por `okK`. No reticulado,
com `okK = ‖·‖∞ ≤ B`, isso é uma solução SIS de norma `2B` (`binding_to_SIS`). -/
theorem bad_kernel (s : RSt D R AssetId) (hs : Inv S catalog corr s) (i : Input D R AssetId)
    (hb : Bad S catalog corr s i) :
    ∃ k k', k ≠ k' ∧ S.okK k = true ∧ S.okK k' = true ∧ S.H (k - k') = 0 := by
  rcases i with ⟨p, x⟩ | a
  · exact hb.elim
  · rcases a with _ | _ | _ | _ | _ | _ | k' <;> try exact hb.elim
    obtain ⟨a, ha, hM, hph, hC, hP, ⟨hk1, hk2⟩, hne⟩ := hb
    obtain ⟨h1, h2, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hs
    have hx : s.provPending = true ∨ s.phase.afterCt = true := by simp [hph, RPhase.afterCt]
    obtain ⟨a', ha', hmk, hm, hkk, hc, hsig⟩ := h4 hx
    rw [ha] at ha'; cases ha'
    obtain ⟨-, e, -⟩ := ct_facts S catalog hm hc hsig
    refine ⟨s.k, k', fun h => hne h.symm, hkk, hk2, ?_⟩
    rw [map_sub, sub_eq_zero]
    exact add_left_cancel (e.symm.trans hk1)

end DrmFormal.PQ.PDPrL
