/-!
# Handshake e canal seguro (implementação em Go)

Modelos de:
* `network/internal/connections/hosts/handshake/handshake.go`
* `network/internal/connections/hosts/gossip/gossiptunnel/gossiptunnel.go`
* `network/internal/connections/hosts/gossip/gossiptunnel/internal/gossipseal/gossipseal.go`
-/

namespace DrmFormal.Channel

/-! ## 1. GAP: o handshake não tem sigilo futuro (forward secrecy)

O segredo é `ECDH(eph_S, static_D)`: só um lado é efêmero. `ephPub`, `Nonce` e
`ChallengeNonce` (o sal do HKDF) trafegam em claro. Quem obtiver depois a chave
de longo prazo de `D` recalcula a semente de todas as sessões já gravadas. -/

structure DH (Priv Pub Sec : Type) where
  pub  : Priv → Pub
  dh   : Priv → Pub → Sec
  comm : ∀ a b, dh a (pub b) = dh b (pub a)

variable {Priv Pub Sec Seed N : Type}

/-- Semente calculada pelo iniciador (`ConnectTo`). -/
def seedSource (D : DH Priv Pub Sec) (kdf : Sec → N → N → Seed)
    (eph : Priv) (destPub : Pub) (n₁ n₂ : N) : Seed :=
  kdf (D.dh eph destPub) n₁ n₂

/-- O que um adversário passivo grava: `(ephPub, Nonce, ChallengeNonce)`. -/
structure Transcript (Pub N : Type) where
  ephPub : Pub
  n₁ : N
  n₂ : N

def attacker (D : DH Priv Pub Sec) (kdf : Sec → N → N → Seed)
    (leakedDestPriv : Priv) (t : Transcript Pub N) : Seed :=
  kdf (D.dh leakedDestPriv t.ephPub) t.n₁ t.n₂

theorem gap_no_forward_secrecy (D : DH Priv Pub Sec) (kdf : Sec → N → N → Seed)
    (eph destPriv : Priv) (n₁ n₂ : N) :
    attacker D kdf destPriv ⟨D.pub eph, n₁, n₂⟩
      = seedSource D kdf eph (D.pub destPriv) n₁ n₂ := by
  simp [attacker, seedSource, D.comm]

/-! ## 2. GAP: o HKDF se esgota e o selador passa a reusar chave e IV

`hkdf.Expand` com SHA-256 entrega no máximo `255·32 = 8160` bytes. `New` lê 32
(IV) e cada `Update` lê 48. Quando o limite chega, `Read` falha *sem* avançar
o estado, e `Seal` ignora o erro de `Update`. A partir daí o selador fica parado:
mesma chave AES, mesmo IV OFB, mesmo `seq` em toda mensagem. O resultado é
keystream reutilizado (`c₁ ⊕ c₂ = m₁ ⊕ m₂`) e replay aceito (o receptor também
fica parado no mesmo `seq`). As confirmações (`sendSuccess`/`sendError`) consomem
o *mesmo* fluxo, então a conta real é de uns 84 dados por direção. -/

def hkdfLimit : Nat := 255 * 32

structure Sealer where
  seq  : Int   -- `currentSeq`
  used : Nat   -- bytes já lidos do HKDF (determina chave e IV)
deriving DecidableEq, Repr

/-- `GossipSealer.Update` com a semântica de erro de `hkdf.Expand`. -/
def update (s : Sealer) : Sealer :=
  if s.used + 48 ≤ hkdfLimit then ⟨s.seq + 1, s.used + 48⟩ else s

/-- `gossipseal.New`: lê 32 bytes de IV e chama `Update`. -/
def new : Sealer := update ⟨-1, 32⟩

/-- `Seal`: emite com o estado atual e depois chama `Update` (erro ignorado). -/
def sealMsg (s : Sealer) : Sealer × Sealer := (s, update s)

def afterSeals : Nat → Sealer
  | 0 => new
  | n + 1 => update (afterSeals n)

/-- Forma fechada: até 168 mensagens o selador avança 48 bytes por vez. -/
theorem afterSeals_closed (k : Nat) (hk : k ≤ 168) :
    afterSeals k = ⟨k, 80 + 48 * k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 80 + 48 * k + 48 ≤ hkdfLimit := by simp [hkdfLimit]; omega
    rw [afterSeals, ih (by omega)]
    simp only [update, h, ↓reduceIte]
    congr 1 <;> omega

/-- Depois de 168 mensagens o selador chega a `seq = 168` e fica parado. -/
theorem gap_hkdf_exhaustion :
    afterSeals 168 = ⟨168, 8144⟩ ∧ update (afterSeals 168) = afterSeals 168 := by
  rw [afterSeals_closed 168 (by omega)]
  exact ⟨rfl, by simp [update, hkdfLimit]⟩

/-- Duas mensagens consecutivas saem com o mesmo material criptográfico. -/
theorem gap_keystream_reuse :
    let s := afterSeals 168
    (sealMsg s).1 = (sealMsg (sealMsg s).2).1 := by
  simp only [sealMsg, gap_hkdf_exhaustion.2]

/-! ## 3. GAP: a "recuperação" de sequência roda antes do MAC

Em `listenConnectionLoop`, um `Sequence > current` faz `UpdateToSeq` sem
verificar o MAC (o próprio código tem um TODO sobre isso), e um
`Sequence < current` fecha a conexão. Basta um pacote forjado, sem
conhecer chave nenhuma, para derrubar o canal. -/

structure Msg where
  seq   : Nat
  macOk : Bool

inductive Out | closed | skipped | accepted | rejected
deriving DecidableEq, Repr

def recv (cur : Nat) (m : Msg) : Out × Nat :=
  if m.seq < cur then (.closed, cur)
  else if cur < m.seq then (.skipped, m.seq)      -- sem checar MAC
  else if m.macOk then (.accepted, cur + 1) else (.rejected, cur)

theorem gap_unauth_resync_dos (cur : Nat) :
    let forged : Msg := ⟨cur + 1, false⟩
    let honest : Msg := ⟨cur, true⟩
    (recv (recv cur forged).2 honest).1 = .closed := by
  have h : ¬ cur + 1 < cur := by omega
  simp [recv, h]

/-- Correção: checar o MAC antes de mexer no estado (e incluir no MAC `Type` e
`SessionId`, que hoje não são autenticados). Com isso uma mensagem sem MAC válido
nunca altera o estado. -/
def recvFixed (cur : Nat) (m : Msg) : Out × Nat :=
  if !m.macOk then (.rejected, cur)
  else if m.seq < cur then (.closed, cur)
  else if cur < m.seq then (.skipped, m.seq)
  else (.accepted, cur + 1)

theorem fixed_forgery_inert (cur : Nat) (m : Msg) (h : m.macOk = false) :
    recvFixed cur m = (.rejected, cur) := by
  simp [recvFixed, h]

end DrmFormal.Channel
