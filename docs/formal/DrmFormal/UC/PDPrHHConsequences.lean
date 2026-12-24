import DrmFormal.UC.PDPrHHProof
import DrmFormal.UC.View

/-!
# Garantias do protocolo real, herdadas de `F_PDPr`

Pelo teorema de transferência (`safe_transfer`), toda propriedade de segurança sobre
as saídas que vale no mundo ideal vale no protocolo real. Aqui as do PDPr-HH,
**para todo padrão de corrupção** e todo ambiente:

* `real_correct`: um cliente honesto nunca recebe um conteúdo que não esteja no
  catálogo, isto é, sem `HH(x) = HH_a` para algum ativo `a`;
* `real_blame_sound`: nenhuma parte honesta é informada de uma falha que culpe uma
  parte honesta;
* `real_fair`: com mediador honesto, o provedor tem a prova de entrega se e só se o
  cliente obteve o conteúdo (via mapa de estados, `StateMap.reach`).

No mundo ideal, as duas primeiras valem por propriedades de `F_PDPr` (`content_valid`,
`out_content`, `out_failed`) e porque o simulador não produz saídas de partes
honestas (`ideal_out_source`).
-/

namespace DrmFormal.UC.PDPrHH

open DrmFormal.UC DrmFormal.UC.PDPr DrmFormal.ZModHH

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [DecidableEq G] {q : ℕ} [NeZero q]
variable {AssetId : Type} [DecidableEq AssetId]
variable (g : G) (catalog : AssetId → G) (corr : Corruption)

/-- O cliente honesto recebe um conteúdo fora do catálogo. -/
def BadContent (os : List (EOut q G AssetId)) : Prop :=
  ∃ x, EOut.out .client (.content x) ∈ os ∧ ∀ a, HH g x ≠ catalog a

/-- Uma parte honesta é informada de uma falha que culpa uma parte honesta. -/
def BadBlame (os : List (EOut q G AssetId)) : Prop :=
  ∃ p b, EOut.out p (.failed b) ∈ os ∧ corr b = false

theorem route_content (o : Out (ZMod q) AssetId) (p : Party) (x : ZMod q)
    (h : route (G := G) o = .inl (.out p (.content x))) : o.msg = .content x := by
  obtain ⟨d, msg⟩ := o
  rcases d with _ | _ | _ <;> rcases msg <;> simp_all [route]

theorem route_failed (o : Out (ZMod q) AssetId) (p b : Party)
    (h : route (G := G) o = .inl (.out p (.failed b))) : o.msg = .failed b := by
  obtain ⟨d, msg⟩ := o
  rcases d with _ | _ | _ <;> rcases msg <;> simp_all [route]

/-- Uma saída do simulador nunca é saída de parte. -/
theorem inj_ne_out (y : AOut q G AssetId) (p : Party) (x : POut q) : y.inj ≠ .out p x := by
  cases y <;> simp [AOut.inj]

theorem ideal_correct :
    SafeOut (ideal g catalog corr (q := q) (AssetId := AssetId)) (BadContent g catalog) := by
  intro st hst i so hso ⟨x, hx, hnot⟩
  have hr := ideal_reach _ _ _ _ _ _ _ st hst
  rcases (ideal_out_source _ _ _ _ _ _ _ st hr i so hso).2 _ hx with ⟨y, hy⟩ | ⟨fs, fi, o, hfs, ho, hro⟩
  · exact inj_ne_out y _ _ hy.symm
  · have hc := out_content (params g catalog) corr fs fi o ho x (route_content o _ x hro)
    obtain ⟨h1, -, -⟩ := content_valid (params g catalog) corr hfs
    obtain ⟨a, -, ha⟩ := h1 x hc
    exact hnot a ha

theorem ideal_blame_sound :
    SafeOut (ideal g catalog corr (q := q) (AssetId := AssetId)) (BadBlame corr) := by
  intro st hst i so hso ⟨p, b, hx, hb⟩
  have hr := ideal_reach _ _ _ _ _ _ _ st hst
  rcases (ideal_out_source _ _ _ _ _ _ _ st hr i so hso).2 _ hx with ⟨y, hy⟩ | ⟨fs, fi, o, hfs, ho, hro⟩
  · exact inj_ne_out y _ _ hy.symm
  · have := out_failed (params g catalog) corr fs fi o ho b (route_failed o p b hro)
    simp_all

/-- **Correção no protocolo real.** Para todo padrão de corrupção, nenhuma execução
(com probabilidade positiva) leva o cliente honesto a receber um conteúdo fora do
catálogo. -/
theorem real_correct (hg : orderOf g = q) :
    SafeOut (real g catalog corr (q := q) (AssetId := AssetId)) (BadContent g catalog) :=
  safe_transfer (emulates g catalog corr hg) _ (ideal_correct g catalog corr)

/-- **Culpa correta no protocolo real.** Para todo padrão de corrupção, nenhuma parte
honesta é informada de uma falha que culpe uma parte honesta. -/
theorem real_blame_sound (hg : orderOf g = q) :
    SafeOut (real g catalog corr (q := q) (AssetId := AssetId)) (BadBlame corr) :=
  safe_transfer (emulates g catalog corr hg) _ (ideal_blame_sound g catalog corr)

/-- **Justiça (fair exchange) no protocolo real.** Com mediador honesto, em todo estado
alcançável o provedor tem a prova de entrega se e só se o cliente obteve o conteúdo,
quaisquer que sejam os desvios do provedor ou do cliente. (Excluímos o caso em que
ambos estão corrompidos, em que não há parte honesta.) Herdado de `F_PDPr.fair`
pelo mapa de estados. -/
theorem real_fair (hg : orderOf g = q) (hM : corr .mediator = false)
    (hPC : ¬(corr .provider = true ∧ corr .client = true)) {s : RSt q G AssetId}
    (h : MReach (real g catalog corr (q := q) (AssetId := AssetId)) s) :
    s.pProof = s.cContent := by
  obtain ⟨-, hr⟩ := (stateMap g catalog corr hg).reach h
  have hF := ideal_reach _ _ _ _ _ _ _ _ hr
  have := fair (params g catalog) corr hM hF
  simpa [stateMap, fmap, fF, hPC] using this

/-- **Visão inteira.** Para todo ambiente e todo número de ativações, a distribuição
da visão completa do ambiente (inclusive tudo o que o adversário viu) é a mesma no
protocolo real e no mundo ideal. -/
theorem real_view_eq (hg : orderOf g = q) (Z : Env (Input q G AssetId) (EOut q G AssetId))
    (n : ℕ) :
    view (real g catalog corr) Z n (real g catalog corr).init Z.init =
      view (ideal g catalog corr) Z n (ideal g catalog corr).init Z.init :=
  view_eq (emulates g catalog corr hg) Z n

end DrmFormal.UC.PDPrHH
