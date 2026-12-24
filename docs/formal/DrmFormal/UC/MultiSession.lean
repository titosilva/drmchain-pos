import DrmFormal.UC.Emulation

/-!
# Várias sessões em paralelo

`Machine.multi M` executa uma família de máquinas `M j`, uma por identificador de
sessão `j`, em paralelo. Cada entrada leva o identificador da sessão a que se
destina, e cada saída é marcada com o identificador de origem. As sessões têm
estados independentes, de modo que a aleatoriedade de uma sessão é independente
da das outras (no PDPr-HH, chaves `k` nunca reutilizadas).

**Teorema (`StateMap.multi`).** Mapas de estados se estendem a sessões paralelas:
se cada `π j` tem um mapa de estados para `φ j`, então `multi π` tem um para
`multi φ`. Consequência: a emulação se mantém com qualquer número de sessões,
com um ambiente que coordena todas elas e com padrões de corrupção diferentes por
sessão.
-/

namespace DrmFormal.UC

open PMF

variable {Sid : Type} [DecidableEq Sid] {I O : Type}

/-- Composição paralela de uma família de sessões. -/
noncomputable def Machine.multi (M : Sid → Machine I O) : Machine (Sid × I) (Sid × O) where
  St   := ∀ j, (M j).St
  init := fun j => (M j).init
  step := fun s ji =>
    ((M ji.1).step (s ji.1) ji.2).map fun r =>
      (Function.update s ji.1 r.1, r.2.map fun o => (ji.1, o))

/-- Aplicar `f` ponto a ponto comuta com atualizar uma coordenada. -/
theorem pointwise_update {α β : Sid → Type} (f : ∀ j, α j → β j) (s : ∀ j, α j) (j : Sid)
    (v : α j) :
    (fun k => f k (Function.update s j v k)) = Function.update (fun k => f k (s k)) j (f j v) := by
  funext k
  by_cases h : k = j
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- Mapas de estados se estendem a sessões paralelas. -/
noncomputable def StateMap.multi {π φ : Sid → Machine I O} (M : ∀ j, StateMap (π j) (φ j)) :
    StateMap (Machine.multi π) (Machine.multi φ) where
  f := fun s j => (M j).f (s j)
  Inv := fun s => ∀ j, (M j).Inv (s j)
  init := by funext j; exact (M j).init
  invInit := fun j => (M j).invInit
  comm := by
    intro s hs ji
    obtain ⟨j, i⟩ := ji
    simp only [Machine.multi]
    rw [← (M j).comm (s j) (hs j) i, PMF.map_comp, PMF.map_comp]
    congr 1
    funext r
    simp only [Function.comp_apply, Prod.map_apply, id]
    rw [pointwise_update (fun k => (M k).f) s j r.1]
    rfl
  pres := by
    intro s hs ji so hso k
    obtain ⟨j, i⟩ := ji
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hso
    let s' : ∀ j, (π j).St := s
    by_cases h : k = j
    · subst h
      show (M k).Inv (Function.update s' k r.1 k)
      rw [Function.update_self]
      exact (M k).pres (s k) (hs k) i r hr
    · show (M k).Inv (Function.update s' j r.1 k)
      rw [Function.update_of_ne h]
      exact hs k

/-- **Emulação com várias sessões.** -/
theorem emulates_multi {π φ : Sid → Machine I O} (M : ∀ j, StateMap (π j) (φ j)) :
    Emulates (Machine.multi π) (Machine.multi φ) :=
  emulates_of_stateMap (StateMap.multi M)

end DrmFormal.UC
