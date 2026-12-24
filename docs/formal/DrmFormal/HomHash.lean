/-!
# HH-PDPR: álgebra do hash homomórfico

Modelo de `docs/diagrams/hh-pdpr-seq.drawio` e `docs/prototypes/hh_pdpr.sage`:

* Provedor gera `K` e envia `E(F) = K + F` ao cliente.
* O mediador verifica `HH(E(F)) = HH(K) · HH(F)`, com `HH(x) = g^x mod p`
  e `HH(F)` público.
* O cliente decifra com `F' = E(F) - K`.

Seja `q` a ordem de `g`. A aplicação `x ↦ g^x` é um isomorfismo `ℤ/q ≅ ⟨g⟩`,
então modelamos `HH` sem perda de generalidade pelo seu expoente reduzido:
`hh x = x mod q`. A operação de grupo `·` sobre as imagens vira a soma mod `q`.
Assim tudo fica em `Int` e só usamos o núcleo do Lean (sem Mathlib).

O que a imagem de `HH` não vê é exatamente o múltiplo de `q`: toda a análise
abaixo sai daí.
-/

namespace DrmFormal.HomHash

/-- Parâmetros do grupo: `q` é a ordem do gerador `g`. -/
structure Params where
  q : Int
  hq : 1 < q

variable (P : Params)

/-- `HH(x) = g^x`, representado pelo expoente reduzido mod `q`. -/
def hh (x : Int) : Int := x % P.q

/-- Operação de grupo sobre as imagens (`g^a · g^b = g^(a+b)`). -/
def mul (a b : Int) : Int := (a + b) % P.q

/-- O teste do mediador. `hE` é o valor assinado pelo cliente, `hK` é calculado
pelo próprio mediador a partir de `K`, e `hF` é o `HH(F)` público. -/
def mediatorCheck (hE hK hF : Int) : Prop := hE = mul P hK hF

/-- Decifração como aparece no diagrama e no protótipo Sage: subtração em `ℤ`. -/
def decInt (E K : Int) : Int := E - K

/-- Decifração corrigida: subtração em `ℤ/q`. -/
def decMod (E K : Int) : Int := (E - K) % P.q

theorem q_pos : 0 < P.q := by have := P.hq; omega
theorem q_ne : P.q ≠ 0 := by have := P.hq; omega

/-! ## 1. Propriedades desejadas que valem -/

/-- `HH` é homomorfismo. -/
theorem hh_hom (x y : Int) : hh P (x + y) = mul P (hh P x) (hh P y) := by
  simp [hh, mul, Int.add_emod]

/-- **Completude**: uma execução honesta passa no teste do mediador. -/
theorem completeness (K F : Int) :
    mediatorCheck P (hh P (K + F)) (hh P K) (hh P F) := by
  simp [mediatorCheck, hh_hom]

/-- **Correção fraca**: se o teste passa, a decifração bate com `F` apenas
*módulo q*. -/
theorem soundness_mod_q (E K F : Int)
    (h : mediatorCheck P (hh P E) (hh P K) (hh P F)) :
    (E - K) % P.q = F % P.q := by
  unfold mediatorCheck hh mul at h
  rw [← Int.add_emod] at h
  rw [Int.sub_emod, h, ← Int.sub_emod, show K + F - K = F by omega]

/-! ## 2. GAP: estouro modular (o provedor entrega conteúdo errado e passa)

Se a decifração é feita em `ℤ` (diagrama e `hh_pdpr.sage`), um provedor
desonesto envia `E' = K + F + q`. O mediador aceita e o cliente recupera
`F + q ≠ F`. Para arquivos maiores que `q` (qualquer arquivo real, já que
`F` é tratado como um inteiro só) isso é inevitável: `HH` não amarra
os bits acima de `log₂ q`.
-/
theorem gap_wraparound (K F : Int) :
    let E' := K + F + P.q
    mediatorCheck P (hh P E') (hh P K) (hh P F) ∧ decInt E' K ≠ F := by
  have hq := P.hq
  refine ⟨?_, ?_⟩
  · have : K + F + P.q = (K + F) + P.q * 1 := by omega
    simp only [mediatorCheck, hh, mul]
    rw [this, Int.add_mul_emod_self_left, ← Int.add_emod]
  · simp [decInt]; omega

/-- Generalização: *todo* `E' ≡ K + F (mod q)` passa, para qualquer `t`. -/
theorem gap_wraparound_family (K F t : Int) :
    mediatorCheck P (hh P (K + F + P.q * t)) (hh P K) (hh P F) := by
  simp only [mediatorCheck, hh, mul]
  rw [Int.add_mul_emod_self_left, ← Int.add_emod]

/-- **Correção**: com conteúdo canônico (`0 ≤ F < q`) e decifração em `ℤ/q`,
o teste do mediador garante que o cliente recupera exatamente `F`.
Consequência: o arquivo precisa ser dividido em blocos `< q`, e o mediador
precisa de um `HH` por bloco (ou de uma combinação aleatória dos blocos). -/
theorem soundness_exact (E K F : Int) (hF0 : 0 ≤ F) (hFq : F < P.q)
    (h : mediatorCheck P (hh P E) (hh P K) (hh P F)) :
    decMod P E K = F := by
  unfold decMod
  rw [soundness_mod_q P E K F h, Int.emod_eq_of_lt hF0 hFq]

/-! ## 3. GAP: o "one-time pad" em `ℤ` do protótipo vaza informação

Em `hh_pdpr.sage`: `K ∈ [1, 2^256]`, `F < 2^256` e `E = F + K` em `ℤ`.
O texto cifrado restringe `F`; nos extremos ele revela `F` por inteiro.
-/
theorem gap_int_otp_leak_low (B K F : Int)
    (hK : 1 ≤ K ∧ K ≤ B) (hF : 0 ≤ F ∧ F < B) (hE : K + F = 1) : F = 0 := by
  omega

theorem gap_int_otp_leak_high (B K F : Int)
    (hK : 1 ≤ K ∧ K ≤ B) (hF : 0 ≤ F ∧ F < B) (hE : K + F = 2 * B - 1) :
    F = B - 1 := by
  omega

/-- Correção: em `ℤ/q` todo par (texto claro, texto cifrado) tem uma chave. -/
theorem mod_otp_exists_key (F E : Int) :
    ∃ K, 0 ≤ K ∧ K < P.q ∧ (K + F) % P.q = E % P.q := by
  refine ⟨(E - F) % P.q, Int.emod_nonneg _ (q_ne P), Int.emod_lt_of_pos _ (q_pos P), ?_⟩
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  simp

/-- ... e ela é única: cifrar é uma bijeção sobre as chaves, ou seja, sigilo perfeito
com `K` uniforme em `[0, q)`. -/
theorem mod_otp_key_unique (F K₁ K₂ : Int)
    (h₁ : 0 ≤ K₁ ∧ K₁ < P.q) (h₂ : 0 ≤ K₂ ∧ K₂ < P.q)
    (h : (K₁ + F) % P.q = (K₂ + F) % P.q) : K₁ = K₂ := by
  have e : K₁ % P.q = K₂ % P.q := by
    have a : K₁ = (K₁ + F) - F := by omega
    have b : K₂ = (K₂ + F) - F := by omega
    rw [a, b, Int.sub_emod, h, ← Int.sub_emod]
  rwa [Int.emod_eq_of_lt h₁.1 h₁.2, Int.emod_eq_of_lt h₂.1 h₂.2] at e

/-! ## 4. GAP: reuso de chave e o que o mediador fica sabendo -/

/-- Mesmo `K` para dois arquivos (ou duas vendas): a diferença dos textos cifrados
é a diferença dos textos claros (two-time pad). -/
theorem gap_key_reuse (K F₁ F₂ : Int) : (K + F₁) - (K + F₂) = F₁ - F₂ := by omega

/-- O mediador recebe `K` em claro. Qualquer um que tenha `K` e também veja `E`
(o próprio mediador, um roteador, um cliente anterior com o mesmo `K`)
recupera `F`. O protocolo exige um mediador *confiável para sigilo*,
e o modelo ideal não diz isso. -/
theorem gap_mediator_learns (K F : Int) : decInt (K + F) K = F := by
  simp [decInt]; omega

/-! ## 5. GAP: `HH(F)` público e determinístico permite ataque de dicionário

Se `F` está num conjunto de candidatos conhecido (catálogo, versões, arquivos de
baixa entropia), `HH(F)` identifica `F`, sem precisar de `K` nem de `E`. -/
theorem gap_dictionary (F : Int) (hF : 0 ≤ F ∧ F < P.q)
    (candidates : List Int) (hc : ∀ x ∈ candidates, 0 ≤ x ∧ x < P.q) :
    ∀ x ∈ candidates, hh P x = hh P F → x = F := by
  intro x hx h
  have := hc x hx
  simp only [hh] at h
  rwa [Int.emod_eq_of_lt this.1 this.2, Int.emod_eq_of_lt hF.1 hF.2] at h

end DrmFormal.HomHash
