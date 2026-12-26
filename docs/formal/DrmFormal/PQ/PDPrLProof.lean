import DrmFormal.PQ.PDPrLCommAdv
import DrmFormal.PQ.PDPrLCommParty
import DrmFormal.PQ.PDPrLPres

/-!
# Teorema principal do PDPr pós-quântico

Para **todo** padrão de corrupção estática:

  `dist₁ (output real Z n) (output ideal Z n) ≤ 2·Pr[Bad] + n·δ`

onde `δ` é o erro do *noise flooding* e `Bad` é o evento ruim de `PDPrL`. O teorema
`bad_kernel` mostra que, num estado alcançável, o evento ruim entrega um vetor não nulo
do núcleo de `H`, da forma `k - k'` (duas chaves aceitas) ou `(c - k) - m` (ciphertext
aceito, chave aceita, conteúdo curto). No reticulado, os dois são soluções SIS.
-/

namespace DrmFormal.PQ.PDPrL

open DrmFormal.UC DrmFormal.UC.PDPr

set_option linter.unusedSectionVars false

variable {D R : Type} [AddCommGroup D] [AddCommGroup R] [DecidableEq D] [DecidableEq R]
variable {AssetId : Type} [DecidableEq AssetId]
variable (S : Scheme D R) (catalog : AssetId → R) (corr : Corruption)

theorem invInit : Inv S catalog corr ({} : RSt D R AssetId) := by
  refine ⟨fun _ => rfl, fun h => absurd rfl h, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [RPhase.afterCt, RPhase.afterRcpt]

theorem fmap_init : fmap corr ({} : RSt D R AssetId) = (ideal S catalog corr).init := by
  simp only [fmap, fF, fS, Fph, Fcontent, ideal, idealWorld, Fpdpr, sim]
  congr 1 <;> cases corr .provider <;> cases corr .client <;> simp

/-- Mapa de estados aproximado do híbrido para o mundo ideal. -/
noncomputable def approxMap {δ : ENNReal} (hS : S.Good δ) :
    ApproxStateMap δ (hyb S catalog corr) (ideal S catalog corr) where
  f       := fmap corr
  Inv     := Inv S catalog corr
  init    := fmap_init S catalog corr
  invInit := invInit S catalog corr
  comm    := by
    intro s hs i
    rcases i with ⟨p, x⟩ | a
    · exact comm_party S catalog corr hS s hs p x
    · show dist₁ ((rstep S catalog corr true s (.adv a)).map (Prod.map (fmap corr) id)) _ ≤ δ
      rw [comm_adv S catalog corr hS s hs a]; exact (dist₁_self _).le.trans bot_le
  pres    := fun s hs i => pres S catalog corr hS s hs i

/-- O híbrido emula aproximadamente o ideal, com erro `n·δ`. -/
theorem hyb_aemulates {δ : ENNReal} (hS : S.Good δ) :
    AEmulates (fun n => n * δ) (hyb S catalog corr) (ideal S catalog corr) :=
  aemulates_of_approxStateMap (approxMap S catalog corr hS)

/-- **Teorema principal (PQ).** Para todo padrão de corrupção, todo ambiente `Z` e todo
horizonte `n`, a distância entre o protocolo real e o mundo ideal é no máximo
`2·Pr[Bad] + n·δ`. -/
theorem real_close_ideal {δ : ENNReal} (hS : S.Good δ)
    (Z : Env (Input D R AssetId) (EOut D R AssetId)) (n : ℕ) :
    dist₁ (output (real S catalog corr) Z n) (output (ideal S catalog corr) Z n) ≤
      2 * pBad (real S catalog corr) (Bad S catalog corr) Z n {} Z.init + n * δ := by
  have h1 := until_bad (real S catalog corr) (rstep S catalog corr true) (Bad S catalog corr)
    (fun s i h => step_eq_of_not_bad S catalog corr s i h) Z n {} Z.init
  have h2 := hyb_aemulates S catalog corr hS Z n
  exact (dist₁_triangle _ (output (hyb S catalog corr) Z n) _).trans (add_le_add h1 h2)

/-- Formas do vetor de núcleo extraído do evento ruim. -/
def KernelShape (v : D) : Prop :=
  (∃ k k', v = k - k' ∧ S.okK k = true ∧ S.okK k' = true) ∨
  (∃ c k m, v = (c - k) - m ∧ S.okC c = true ∧ S.okK k = true ∧ S.okM m = true)

/-- Provedor corrompido: `c - k` é pré-imagem de `H_a`; se não é curta ou difere da já
entregue, subtrair a pré-imagem curta dá um vetor não nulo no núcleo. -/
theorem pc_kernel (hcat : ∀ a, ∃ m, S.okM m = true ∧ S.H m = catalog a)
    {s : RSt D R AssetId} {a : AssetId} {k : D}
    (hcK : S.H s.c = catalog a + S.H k) (hk : S.okK k = true) (hcC : S.okC s.c = true)
    (h12 : s.cContent = true → S.okM s.m = true ∧ S.H s.m = catalog a)
    (hb : (s.cContent = false ∧ S.okM (s.c - k) = false) ∨ (s.cContent = true ∧ s.c - k ≠ s.m)) :
    ∃ v, v ≠ 0 ∧ S.H v = 0 ∧ KernelShape S v := by
  have hx : S.H (s.c - k) = catalog a := by rw [map_sub, hcK]; abel
  rcases hb with ⟨_, hm⟩ | ⟨hcc, hne⟩
  · obtain ⟨m, hm1, hm2⟩ := hcat a
    refine ⟨(s.c - k) - m, ?_, ?_, Or.inr ⟨s.c, k, m, rfl, hcC, hk, hm1⟩⟩
    · intro h; rw [sub_eq_zero] at h; rw [h, hm1] at hm; exact absurd hm (by simp)
    · rw [map_sub, hx, hm2, sub_self]
  · obtain ⟨hm1, hm2⟩ := h12 hcc
    refine ⟨(s.c - k) - s.m, sub_ne_zero.mpr hne, ?_, Or.inr ⟨s.c, k, s.m, rfl, hcC, hk, hm1⟩⟩
    rw [map_sub, hx, hm2, sub_self]

/-- **Redução do evento ruim.** Se o catálogo tem pré-imagens curtas (foi gerado
honestamente), então, num estado que satisfaz o invariante, o evento ruim entrega um
vetor não nulo `v` com `H v = 0` e de uma das formas de `KernelShape`. No reticulado,
`v` é uma solução SIS de norma `2M + 2B` (`lattice_bad_SIS`). -/
theorem bad_kernel (hcat : ∀ a, ∃ m, S.okM m = true ∧ S.H m = catalog a)
    (s : RSt D R AssetId) (hs : Inv S catalog corr s) (i : Input D R AssetId)
    (hb : Bad S catalog corr s i) :
    ∃ v, v ≠ 0 ∧ S.H v = 0 ∧ KernelShape S v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  rcases i with ⟨p, x⟩ | a
  · exact hb.elim
  · rcases a with _ | _ | _ | _ | _ | _ | k'
    · -- deliver: liquidação pelo mediador honesto
      obtain ⟨a, ha, hph, hM, hsC, hsk, hkk, hP, hC, hb⟩ := hb
      have hy : s.phase.afterRcpt = true := by simp [hph, RPhase.afterRcpt]
      obtain ⟨r1, r2, r3⟩ := h5 hC hy
      refine pc_kernel S catalog hcat (r2.symm.trans hsk) hkk r3 (fun hcc => ?_) hb
      rcases h13 hP hC hcc with h | h <;> simp [hph] at h
    · exact hb.elim
    · exact hb.elim
    · exact hb.elim
    · exact hb.elim
    · -- mSettle
      obtain ⟨a, ha, hM, hph, hsC, hsk, hkk, hP, hC, hb⟩ := hb
      have hy : s.phase.afterRcpt = true := by simp [hph, RPhase.afterRcpt]
      obtain ⟨r1, r2, r3⟩ := h5 hC hy
      refine pc_kernel S catalog hcat (r2.symm.trans hsk) hkk r3 (fun hcc => ?_) hb
      obtain ⟨a', ha', hm1, hm2⟩ := h12 hP hC hph hcc
      rw [ha] at ha'; cases ha'; exact ⟨hm1, hm2⟩
    · -- mKey
      obtain ⟨a, ha, hM, hph, hC, ⟨hk1, hk2⟩, hb⟩ := hb
      have hy : s.phase.afterRcpt = true := by simp [hph, RPhase.afterRcpt]
      obtain ⟨r1, r2, r3⟩ := h5 hC hy
      rcases hb with ⟨hP, hne⟩ | ⟨hP, -, hb⟩
      · have hx : s.provPending = true ∨ s.phase.afterCt = true := by simp [hph, RPhase.afterCt]
        obtain ⟨a', ha', hmk, hm, hkk, hc, hsig⟩ := h4 hP hx
        rw [ha] at ha'; cases ha'
        obtain ⟨-, e, -⟩ := ct_facts S catalog hm hc hsig
        refine ⟨s.k - k', sub_ne_zero.mpr (fun h => hne h.symm), ?_,
          Or.inl ⟨s.k, k', rfl, hkk, hk2⟩⟩
        rw [map_sub, sub_eq_zero]
        exact add_left_cancel (e.symm.trans hk1)
      · refine pc_kernel S catalog hcat hk1 hk2 r3 (fun hcc => ?_) hb
        obtain ⟨a', ha', hm1, hm2⟩ := h12 hP hC hph hcc
        rw [ha] at ha'; cases ha'; exact ⟨hm1, hm2⟩

end DrmFormal.PQ.PDPrL
