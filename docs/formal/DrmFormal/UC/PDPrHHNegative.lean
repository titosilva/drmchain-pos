import DrmFormal.UC.PDPrHHSingle

/-!
# Resultado negativo: sem a checagem de chave pelo cliente, não há simulador

O artigo original não manda o cliente conferir a chave liberada pelo mediador.
Aqui mostramos que isso é **necessário**: no protocolo sem a checagem
(`realNC`), com mediador corrompido, **nenhum simulador** faz o mundo ideal
indistinguível do real.

O ambiente distinguidor faz uma sessão honesta até o mediador corrompido receber
o pacote. Em seguida, manda o mediador liberar a chave `0` e aposta `1` se o cliente
honesto produzir um conteúdo diferente de `m`.
* No real, o cliente produz `c − 0 = m + k`, que é diferente de `m` sempre que `k ≠ 0`.
* No ideal, as saídas do cliente honesto vêm só de `F_PDPr`, que só entrega o `m`
  provisionado. O simulador não pode produzir saídas de partes honestas (tipo
  `AOut`) nem provisionar em nome do provedor honesto (filtro `simOk`).

O resultado também mostra que o framework não é vacuamente satisfazível: as
restrições sobre o simulador têm consequência.
-/

namespace DrmFormal.UC.PDPrHH

open DrmFormal.UC DrmFormal.UC.PDPr DrmFormal.ZModHH

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [DecidableEq G] {q : ℕ} [NeZero q]
variable {AssetId : Type} [DecidableEq AssetId]
variable (g : G) (catalog : AssetId → G) (corr : Corruption)

/-! ## O protocolo sem a checagem -/

/-- Igual a `realStep`, exceto que o cliente honesto aceita qualquer chave liberada. -/
noncomputable def realNCStep (s : RSt q G AssetId) :
    Input q G AssetId → PMF (RSt q G AssetId × List (EOut q G AssetId))
  | .adv (.mKey k) =>
      PMF.pure <|
        if corr .mediator ∧ s.phase = .mHas ∧ corr .client = false then
          ({ s with cContent := true }, [.out .client (.content (s.c - k))])
        else (s, [])
  | i => realStep g catalog corr s i

noncomputable def realNC : Machine (Input q G AssetId) (EOut q G AssetId) where
  St   := RSt q G AssetId
  init := {}
  step := realNCStep g catalog corr

/-! ## O ambiente distinguidor -/

section Env

variable (m : ZMod q) (a : AssetId)

def badInputs : ℕ → Input q G AssetId
  | 0 => .party .client (.request a)
  | 1 => .adv .deliver
  | 2 => .party .provider (.provision m)
  | 3 => .adv .deliver
  | 4 => .adv .deliver
  | 5 => .adv .deliver
  | 6 => .adv (.mKey 0)
  | _ => .adv .deliver

/-- Uma saída "ruim": o cliente honesto recebeu algo diferente de `m`. -/
def isBad : EOut q G AssetId → Bool
  | .out .client (.content x) => decide (x ≠ m)
  | _ => false

noncomputable def Zbad : Env (Input q G AssetId) (EOut q G AssetId) where
  St      := ℕ × Bool
  init    := (0, false)
  next    := fun z => PMF.pure (badInputs m a z.1, (z.1 + 1, z.2))
  observe := fun z os => (z.1, z.2 || os.any (isBad m))
  guess   := fun z => z.2

end Env

/-! ## Mundo real: o ambiente ganha com probabilidade positiva -/

theorem real_wins (hq : 1 < q) (m : ZMod q) (a : AssetId) (hcat : catalog a = HH g m) :
    true ∈ (output (realNC g catalog (only .mediator)) (Zbad m a) 7).support := by
  have h10 : (1 : ZMod q) ≠ 0 := by
    have : Fact (1 < q) := ⟨hq⟩
    exact one_ne_zero
  simp [output, exec, Zbad, badInputs, realNC, realNCStep, realStep, only, hcat,
    PMF.mem_support_bind_iff, isBad, verify, settleOut]
  exact ⟨1, by simp [unif_apply], h10⟩

/-! ## Mundo ideal: o ambiente nunca ganha, qualquer que seja o simulador -/

section IdealSide

variable (m : ZMod q) (a : AssetId)

/-- Executar `F` sobre entradas que não provisionam nada mantém o conteúdo, e toda
entrega de conteúdo é o conteúdo registrado. -/
theorem runF_content (is : List (In (ZMod q) AssetId))
    (his : ∀ i ∈ is, ∀ m', i ≠ .party .provider (.provision m')) :
    ∀ st : St (ZMod q) AssetId,
      St.content (runF (Fpdpr g catalog corr) st is).1 = st.content ∧
      ∀ o ∈ (runF (Fpdpr g catalog corr) st is).2, ∀ x, o.msg = .content x →
        st.content = some x := by
  induction is with
  | nil => intro st; simp [runF]
  | cons i is ih =>
    intro st
    have hi := his i (by simp)
    have hrest := ih (fun j hj => his j (by simp [hj]))
    have hc : (step (params g catalog) corr st i).1.content = st.content := by
      rcases content_step (params g catalog) corr st i with h | ⟨m', rfl, -⟩
      · exact h
      · exact absurd rfl (hi m')
    obtain ⟨r1, r2⟩ := hrest (step (params g catalog) corr st i).1
    refine ⟨?_, ?_⟩
    · exact r1.trans hc
    · intro o ho x hx
      change o ∈ (step (params g catalog) corr st i).2 ++
        (runF (Fpdpr g catalog corr) (step (params g catalog) corr st i).1 is).2 at ho
      simp only [List.mem_append] at ho
      rcases ho with ho | ho
      · exact out_content (params g catalog) corr st i o ho x hx
      · rw [← hc]; exact r2 o ho x hx

/-- Uma saída roteada de `F` que seja "ruim" vem de uma entrega de conteúdo `x ≠ m`. -/
theorem route_bad (o : Out (ZMod q) AssetId) (e : EOut q G AssetId)
    (h : route o = .inl e) (hb : isBad m e = true) :
    ∃ x, o.msg = .content x ∧ x ≠ m := by
  obtain ⟨d, msg⟩ := o
  rcases d with (_ | _ | _) | _ | _ <;> rcases msg <;> simp [route] at h <;> subst h <;>
    simp_all [isBad]

theorem inj_not_bad (x : AOut q G AssetId) : isBad m x.inj = false := by
  cases x <;> rfl

/-- Invariante do mundo ideal: o conteúdo registrado em `F` é `none` ou `m`. -/
def JI (st : St (ZMod q) AssetId) : Prop := st.content = none ∨ st.content = some m

/-- O ambiente distinguidor só provisiona `m`. -/
theorem badInputs_ok (j : ℕ) :
    ∀ p x m', badInputs (G := G) m a j = .party p x → x = .provision m' → m' = m := by
  intro p x m' h hx
  subst hx
  rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> simp_all [badInputs]

/-- Um passo do mundo ideal, com qualquer simulador, a partir de uma entrada do
ambiente distinguidor, preserva `JI` e não produz saída ruim. -/
theorem ideal_step_safe
    (S : Simulator (AdvCmd q G AssetId) (In (ZMod q) AssetId) (Out (ZMod q) AssetId)
      (AOut q G AssetId))
    (st : St (ZMod q) AssetId × S.St) (hst : JI m st.1) (j : ℕ) :
    ∀ so ∈ ((idealWorld (Fpdpr g catalog (only .mediator)) S AOut.inj route toF
        (simOk (only .mediator)) (only .mediator)).step st (badInputs m a j)).support,
      JI m so.1.1 ∧ ∀ e ∈ so.2, isBad m e = false := by
  intro so hso
  -- toda saída é roteada de `F` ou injetada do simulador
  have key : ∀ (fs : St (ZMod q) AssetId) (os : List (Out (ZMod q) AssetId)) (ss : S.St)
      (pre : List (AOut q G AssetId)),
      (∀ o ∈ os, ∀ x, o.msg = .content x → fs.content = some x) → JI m fs →
      ∀ r ∈ (handle S AOut.inj route ss os).support,
        ∀ e ∈ pre.map AOut.inj ++ r.2, isBad m e = false := by
    intro fs os ss pre hos hfs r hr e he
    simp only [List.mem_append, List.mem_map] at he
    rcases he with ⟨x, -, rfl⟩ | he
    · exact inj_not_bad m x
    · rcases handle_out S AOut.inj route os ss r hr e he with ⟨o, ho, hre⟩ | ⟨x, rfl⟩
      · by_contra hb
        obtain ⟨x, hx, hxm⟩ := route_bad m o e hre (by simpa using hb)
        have := hos o ho x hx
        rcases hfs with h | h <;> rw [h] at this <;> simp_all
      · exact inj_not_bad m x
  have hin := badInputs_ok (G := G) m a j
  generalize badInputs m a j = i at hso hin
  rcases i with ⟨p, x⟩ | c
  · -- entrada de parte honesta, vinda do ambiente
    simp only [idealWorld, only, toF, Fpdpr, decide_eq_true_eq] at hso
    split_ifs at hso with hp
    · have h' : so = (st, []) := (PMF.mem_support_pure_iff _ _).mp hso
      subst h'; exact ⟨hst, by simp⟩
    · obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hso
      refine ⟨?_, ?_⟩
      · rcases content_step (params g catalog) (only .mediator) st.1 (.party p x) with h | ⟨m', h, h'⟩
        · simpa [JI, h] using hst
        · cases h
          have := hin _ _ m' rfl rfl
          subst this
          exact .inr h'
      · intro e he
        exact key st.1 _ st.2 [] (fun o ho x hx => out_content _ _ _ _ o ho x hx) hst r hr e
          (by simpa using he)
  · -- comando para o adversário: passa pelo simulador
    obtain ⟨r, -, hr2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hso
    obtain ⟨h, hh, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr2
    have hok : ∀ i ∈ r.2.2.filter (simOk (only .mediator)), ∀ m',
        i ≠ .party .provider (.provision m') := by
      intro i hi m' heq
      subst heq
      simp [simOk, only] at hi
    obtain ⟨c1, c2⟩ := runF_content g catalog (only .mediator) _ hok st.1
    refine ⟨?_, ?_⟩
    · unfold JI; rw [c1]; exact hst
    · intro e he
      exact key st.1 _ r.1 r.2.1 c2 hst h hh e he

/-- Em nenhuma execução do mundo ideal o ambiente distinguidor aposta `1`. -/
theorem ideal_never_wins
    (S : Simulator (AdvCmd q G AssetId) (In (ZMod q) AssetId) (Out (ZMod q) AssetId)
      (AOut q G AssetId)) (n : ℕ) :
    ∀ (st : St (ZMod q) AssetId × S.St) (j : ℕ), JI m st.1 →
      true ∉ (exec (idealWorld (Fpdpr g catalog (only .mediator)) S AOut.inj route toF
        (simOk (only .mediator)) (only .mediator)) (Zbad m a) n st (j, false)).support := by
  induction n with
  | zero => intro st j _; simp [exec, Zbad]
  | succ n ih =>
    intro st j hst hmem
    simp only [exec] at hmem
    obtain ⟨iz, hiz, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    have hiz' : iz = (badInputs m a j, (j + 1, false)) := (PMF.mem_support_pure_iff _ _).mp hiz
    subst hiz'
    obtain ⟨so, hso, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    obtain ⟨h1, h2⟩ := ideal_step_safe g catalog m a S st hst j so hso
    have hobs : (Zbad m a).observe (j + 1, false) so.2 = (j + 1, false) := by
      simp only [Zbad, Bool.false_or, Prod.mk.injEq, true_and]
      rw [List.any_eq_false]
      intro e he
      simp [h2 e he]
    rw [hobs] at hmem
    exact ih so.1 (j + 1) h1 hmem

end IdealSide

/-! ## O teorema -/

/-- **Sem a checagem de chave pelo cliente, PDPr-HH não realiza `F_PDPr`.** Com mediador
corrompido e `q > 1`, para **todo** simulador `S` (que só vê o que `F` vaza, só produz a
visão do adversário e só aciona `F` por partes corrompidas), existe um ambiente que
distingue o protocolo real do mundo ideal. -/
theorem no_simulator_without_key_check (hq : 1 < q) (m : ZMod q) (a : AssetId)
    (hcat : catalog a = HH g m)
    (S : Simulator (AdvCmd q G AssetId) (In (ZMod q) AssetId) (Out (ZMod q) AssetId)
      (AOut q G AssetId)) :
    ¬ Emulates (realNC g catalog (only .mediator) (q := q) (AssetId := AssetId))
      (idealWorld (Fpdpr g catalog (only .mediator)) S AOut.inj route toF
        (simOk (only .mediator)) (only .mediator)) := by
  intro h
  have hr := real_wins g catalog hq m a hcat
  rw [h (Zbad m a) 7] at hr
  exact ideal_never_wins g catalog m a S 7 _ 0 (by simp [JI, Fpdpr, idealWorld]) hr

end DrmFormal.UC.PDPrHH
