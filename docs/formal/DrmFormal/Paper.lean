import DrmFormal.HomHash

/-!
# Gaps específicos do artigo JBCS 2025 (round 3)

"A scheme based on Proof-of-Download blockchain for Digital Rights Management and
Traitor Detection", repositório `titosilva/papers`, pasta `drm-td-jbcs-2025-round3`.

1. GHash/GCrypt: o termo de erro `c_ε` é escolhido pelo provedor, então a verificação
   não tem *binding* nenhum (o artigo diz "weak binding").
2. Reputação TPoW: `T(p) = 0` é permanente e depende só de o cliente assinar o recibo
   certo. Um cliente desonesto zera a reputação de um provedor honesto.
3. Detecção de traidores: o segredo entregue (`F`, a chave AES "minificada") é o mesmo
   para todos os compradores, então um vazamento de `F` não aponta ninguém.
-/

namespace DrmFormal.Paper
open DrmFormal.HomHash

/-! ## 1. GHash: o erro escolhido pelo provedor absorve qualquer texto cifrado

`GHash(m, m_ε) = m_ε + A·m`, com `A` linear (eq. `ghash-def`). Abstraímos `A` como
*qualquer* função `Int → Int`; o ataque nem usa linearidade. O cliente calcula
`GHash(c, c_ε)` com o `c_ε` **recebido do provedor** (passo 3 da seção "improved
approach"), e o mediador compara com `GHash(m,m_ε) + GHash(k,k_ε)`. -/

def ghash (A : Int → Int) (m e : Int) : Int := e + A m

/-- Para qualquer lixo `c'`, o provedor escolhe `c_ε' := alvo − A c'` e a verificação
passa. Se `c' ≠ m + k`, o cliente decifra `c' − k ≠ m`. -/
theorem gap_ghash_no_binding (A : Int → Int) (target c' k m : Int) (hc : c' ≠ m + k) :
    let cε' := target - A c'
    ghash A c' cε' = target ∧ c' - k ≠ m := by
  refine ⟨by simp [ghash], by omega⟩

/-! ## 2. Griefing contra a reputação (TPoW, `T(p)`)

Pay-then-download: o cliente paga e, se não houver prova de download válida em `W`
blocos, `T(p)` vai a 0 *para sempre*. A prova válida exige que o recibo assinado pelo
cliente passe na verificação. Como o provedor não assina o `c` que enviou, ele não tem
como provar que o erro foi do cliente. -/

variable (P : Params)

theorem hh_succ_ne (c : Int) : hh P (c + 1) ≠ hh P c := by
  intro h
  simp only [hh] at h
  have h1 : ((c + 1) - c) % P.q = 0 := by
    rw [Int.sub_emod, h]; simp
  have hq := P.hq
  rw [show c + 1 - c = 1 by omega, Int.emod_eq_of_lt (by omega) hq] at h1
  cases h1

/-- Cliente desonesto: recebe `c = K + F` corretamente e assina `HH(c + 1)`. -/
def griefReceipt (K F : Int) : Int := hh P (K + F + 1)

/-- A prova de download do provedor honesto é rejeitada, e com isso `T(p) := 0`. -/
theorem gap_reputation_griefing (K F : Int) :
    ¬ mediatorCheck P (griefReceipt P K F) (hh P K) (hh P F) := by
  intro h
  have hc := completeness P K F
  unfold mediatorCheck at h hc
  rw [← hc] at h
  exact hh_succ_ne P (K + F) h

/-- Trustness do artigo, modelada como estado permanente. -/
def trust (proofValid : Bool) (prev : Bool) : Bool := prev && proofValid

theorem trust_permanent (rest : List Bool) :
    rest.foldl (fun t v => trust v t) (trust false true) = false := by
  induction rest with
  | nil => rfl
  | cons v vs ih => simpa [trust] using ih

/-! ## 3. Detecção de traidores: o segredo entregue é igual para todos

A licença `Sign_P(PK ‖ Metadata ‖ HH(F))` é individual, mas o que de fato abre o
conteúdo (a chave AES `F`, e o arquivo decifrado) é idêntico entre os compradores.
Nenhuma função do artefato vazado identifica o traidor. -/

theorem gap_untraceable {Client : Type} (c₁ c₂ : Client) (h : c₁ ≠ c₂)
    (delivered : Client → Int) (same : delivered c₁ = delivered c₂) :
    ¬ ∃ trace : Int → Client, ∀ c, trace (delivered c) = c := by
  rintro ⟨t, ht⟩
  exact h (by rw [← ht c₁, same, ht c₂])

end DrmFormal.Paper
