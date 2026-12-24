# Análise do artigo JBCS 2025 (round 3)

**Artigo:** *A scheme based on Proof-of-Download blockchain for Digital Rights Management and Traitor Detection*, de Silva, Costa e Gondim.
**Fonte analisada:** `titosilva/papers`, arquivo `drm-td-jbcs-2025-round3/source/main.tex`. É a versão mais recente do repositório; `base.tex` difere dela só nos comentários e no e-mail.
**Formalização:** `docs/formal/`. Os teoremas citados abaixo compilam com `lake build`.

Os números de linha se referem a `main.tex`.

---

## 1. Resumo do que o artigo propõe

| Componente | Proposta |
|---|---|
| Modelo de ameaça | Ghost provider, ghost client, traidor, verificador HBC, provedor desonesto (Tab. 2) |
| PDPr genérico | `E_K(H(F)) = H(E_K(F))`, recibo `r = Sign_C(H(E_K(F)))`, mediador verifica com `K` e o libera |
| Implementações | FHE (descartada por custo), LtHash/PoDl (descartada por quebrar sigilo), **GHash/GCrypt**, **Homomorphic Hiding (HH)** |
| Minificação | Arquivo cifrado com AES e distribuído publicamente; o PDPr roda só sobre a chave AES |
| Pagamento | Pay-then-download; lock-then-prove (ZKTLC); lock-then-prove com validação externa |
| Consenso | TPoW (N soluções por bloco, reputação, desempate) e PoDlE (PoS com tokens de mediação, commit-reveal, comitê) |
| TD | Licença `Sign_P(PK ‖ Metadata ‖ HH(F))` verificada pelo player |
| Resultados | Benchmarks de LtHash, GHash, GCrypt e HH (grupo Oakley 2, de 1024 bits) |

---

## 2. Gaps críticos (afetam as afirmações centrais)

### 2.1 GHash/GCrypt não tem binding nenhum, não só "weak binding"
*Seção "PDPr through homomorphic hash – an improved approach", l. 416–439.*

O cliente calcula `GHash(c, c_ε)` usando o `c_ε` **enviado pelo próprio provedor** (passo 2–3). Como `GHash(m, m_ε) = m_ε + A·m`, um provedor desonesto envia qualquer `c'` com
`c_ε' = GHash(m,m_ε) + GHash(k,k_ε) − A·c'`.
A verificação do mediador passa, e o cliente decifra `c' − k ≠ m`. O ghost provider, justamente a ameaça que o PDPr deveria impedir (Tab. 2), vence sempre. O ataque nem usa a linearidade de `A`.
- Lean: `Paper.gap_ghash_no_binding`.
- O artigo chama isso de "weak binding" (l. 439) e o resultado (l. 860) diz que o protocolo "offers simplicity and security". Essa afirmação precisa sair, ou então o `c_ε` não pode vir do provedor.

### 2.2 Detecção de traidores não rastreia o conteúdo vazado
*Subseção "Licensing and Traitor Detection", l. 708–740.*

A chave AES minificada `F` é a mesma para todos os compradores: `HH(F)` é anunciado uma única vez, e o arquivo cifrado é público via BitTorrent. Daí:
- um comprador que vaze `F`, ou o arquivo decifrado, entrega o conteúdo a qualquer pessoa, e o artefato vazado é idêntico ao de todos os outros compradores. **Nenhuma função do artefato vazado identifica o traidor** (Lean: `Paper.gap_untraceable`);
- a licença só detecta quem compartilha *licença + chave privada junto* (o próprio texto admite isso, l. 725). Ela depende de um player confiável que exija a licença, o que é a premissa clássica de DRM com cliente confiável. Isso contradiz o "media-agnostic, sem hardware caro" e não é traitor tracing no sentido da literatura (Chor–Fiat–Naor, Boneh–Franklin), que exige material distinto por usuário.
- Sugestão: chave de conteúdo (ou fingerprint) diferente por cliente, ou reduzir a afirmação para "license authentication".

### 2.3 Griefing: um cliente zera a reputação de qualquer provedor honesto
*TPoW, "Reputation of provider nodes", l. 592–609, e pay-then-download, l. 505–513.*

`T(p) = 0` é **permanente** quando não aparece uma prova de download válida depois do pagamento. A validade da prova depende só de o cliente assinar o recibo certo. Um cliente desonesto paga, recebe `c` corretamente, assina `HH(c+1)`, e o provedor honesto fica sem prova e perde a reputação para sempre. Como o provedor nunca assina o `c` que enviou, não existe evidência para uma disputa: os cenários "provedor trapaceou" e "cliente mentiu" são indistinguíveis para o mediador.
- Lean: `Paper.gap_reputation_griefing`, `Paper.trust_permanent`, `Protocol.gap_no_blame`.
- Correção: o provedor assina `(sessão, assetId, HH(c))` ao enviar `c`. Assim o mediador consegue checar `HH(c)` contra o recibo e atribuir a culpa.

### 2.4 "OTP em ℤ" e decifração em ℤ estão incorretos para HH
*l. 450, 470 e 480 ("The encryption algorithm is, in fact, safe under unique keys").*

- Não existe distribuição uniforme sobre ℤ. Com `k` limitado (como em `hh_pdpr.sage`), `c = F + k` vaza `F` nos extremos (Lean: `HomHash.gap_int_otp_leak_low/high`). O sigilo perfeito só vale em `ℤ_q` com `k` uniforme (`mod_otp_exists_key`, `mod_otp_key_unique`), onde `q` é a ordem de `g`.
- `HH` só enxerga `F mod q`: o provedor envia `c' = F + k + q`, a verificação passa e o cliente calcula `c' − k = F + q` (`gap_wraparound`, conferido numericamente com o grupo RFC 3526). A decifração precisa ser `(c − k) mod q`, com `F < q` (`soundness_exact`).

### 2.5 A segurança efetiva de `HH(F)` é metade do tamanho da chave, e o grupo está obsoleto
*l. 480 e 825.*

`HH(F) = g^F` é público, e `F` é uma chave AES num intervalo conhecido `[0, 2^n)`. O algoritmo canguru de Pollard (lambda) recupera `F` em cerca de `2^{n/2}` operações de grupo:
- chave de 128 bits (Tabs. 7–8): **~2^64**, ao alcance de um atacante com recursos;
- chave de 256 bits: ~2^128, aceitável.

Além disso, o grupo Oakley 2 (1024 bits, RFC 2409) dá cerca de 80 bits de segurança e já é desaconselhado (RFC 8247, pós-Logjam). Recomendo grupo de ≥ 2048 bits ou curva elíptica, chave de 256 bits, e o argumento de "one-way" feito em cima do intervalo conhecido, não de ℤ inteiro.

---

## 3. Gaps importantes (afirmações não sustentadas)

### 3.1 Zero-knowledge e soundness são argumentados informalmente
*l. 273–285 e 482–484.*

- O simulador troca a assinatura do cliente real por uma de um "cliente fictício". Isso não é uma simulação da visão real. A visão real inclui `Sign_C`, que o simulador não sabe produzir; o correto seria enunciar ZK *dado* `Sign_C` como oráculo, ou admitir que a assinatura vaza a identidade.
- Na versão com licença, a visão inclui `PK`, `Metadata` e até certificado ICP-Brasil (l. 738), e tudo isso vai para o verificador e possivelmente para a cadeia. O protocolo não é ZK para a privacidade do cliente, e o modelo de ameaça não trata isso.
- "A assinatura do cliente prova que ele conhece `c`" (l. 484) não é prova de conhecimento: o cliente assina um valor de grupo, e nada amarra esse valor a quem o assina. A "completude com alta probabilidade" também não tem nenhum evento probabilístico definido.
- Recomendação: enunciar uma funcionalidade ideal (o artigo já promete UC como trabalho futuro, l. 289 e 915) e trocar "is a zero-knowledge proof" por "admits a simulation argument for an HBC mediator".

### 3.2 O recibo não amarra sessão, provedor nem ativo
*l. 459–471, fig. de licenciamento.*

`P = Sign_C(HH(c) ‖ Metadata)` não tem nonce de sessão, id do provedor, id do ativo nem timestamp. Consequências:
- replay em compras repetidas (`Protocol.gap_replay`);
- como o OTP não compromete com o texto claro, o mesmo recibo vale para *qualquer* ativo do catálogo (`k' = c − F₂`) se a verificação não fixar o ativo pelo pagamento (`Protocol.gap_content_substitution`). No lock-then-prove o contrato fixa o ativo; no pay-then-download isso precisa ser explícito.

### 3.3 O sigilo depende de o canal provedor→cliente ser confidencial, e isso não está escrito
No TPoW "each confirmed mediation key will be published in the blockchain blocks" (l. 565). Então `k` (ou `k_seed` no GCrypt) fica **público**, e quem observar `c` em trânsito recupera `F`. O modelo precisa exigir canal seguro P→C. O "hybrid model" com `F_SC` dos diagramas do drmchain-pos já faz isso; vale levar para o artigo.

### 3.4 GCrypt com chave expandida de semente curta não tem sigilo perfeito
*l. 388 e 421.*

`k` sai de um DRBG a partir de `k_seed`, uma semente curta para caber na cadeia. A segurança passa a ser computacional, limitada pelo tamanho da semente e pelo DRBG, e não "perfect secrecy (Shannon)". Ajustar o texto.

### 3.5 Fair exchange só existe no lock-then-prove
No pay-then-download o cliente paga primeiro e a única punição é reputação (que ainda está sujeita ao griefing do §2.3). No PDPr "puro", o recibo vai para o provedor antes de `K` ser liberado (`Protocol.gap_unfair`). O artigo reconhece isso parcialmente (l. 513). Falta uma tabela dizendo quais garantias de justiça cada esquema de pagamento oferece. A versão corrigida, com atestado do mediador atômico com a liberação de `K`, está provada em `Protocol.fixed_fair`.

### 3.6 Consenso: propriedades afirmadas como "proven" sem prova
*Conclusão, l. 909: "proven persistence".*

**TPoW:**
- persistence e liveness são argumentados em prosa, sem modelo de rede nem limite de adversário;
- o número de head forks `C(R,N)` cresce rápido, e a regra de desempate por reputação é manipulável por Sybil (downloads falsos), com custo apenas "não lucrativo" sem quantificação;
- o reward depende de `W` e da latência de confirmação, que não foi medida.

**PoDlE:**
- **Viés no commit-reveal:** o número final é o XOR dos valores revelados, e um participante que não revela não sofre punição (só o forger que não propõe é punido). O último a revelar escolhe entre dois resultados, o clássico *last-revealer attack*. Faltam punição para quem não revela, ou um VRF/VDF.
- O comitê são os "N maiores commitments", decididos na revelação: grinding sobre quantos tokens comprometer.
- A supermaioria de 2/3 não vem acompanhada da hipótese "< 1/3 do stake comprometido é bizantino".
- "Votaram corretamente" (recompensa de 1/10) não está definido.
- A sincronia depende de relógios (`Unix timestamp mod 60`) e de janelas de 6 s, mas não há hipótese de sincronização de relógios nem tratamento de ataques a NTP.
- O token é cunhado por mediação, e um mediador que também controla cliente e provedor cunha tokens pagando taxas que podem voltar para ele quando ele mesmo é forger. O argumento de "unprofitable" (l. 701) precisa de conta.

**SPV contra Ethereum:** SPV no estilo Bitcoin não se aplica diretamente ao Ethereum PoS (é preciso light client com sync committee). Vale precisar como a download chain acompanha a payment chain.

---

## 4. Gaps menores e de redação

- **l. 251/261:** a "propriedade" `E_K(H(F)) = H(E_K(F))` não fecha tipos em geral. As instâncias reais usam `HH(F+k) = HH(F)·HH(k)`. Vale apresentar o genérico já na forma homomórfica, com `Verify(r, K, H(F))`.
- **l. 265:** "não se recupera `F` porque `H` é one-way". One-wayness não impede vazamento parcial nem brute force num domínio pequeno (ver §2.5).
- **l. 269:** "provide the key to the **provider**" deveria ser "to the **client**".
- **l. 414:** "asset minimization" e "asset minification" são o mesmo termo com dois nomes.
- **l. 444:** `(ℤ/ℤ_p)^×` deveria ser `(ℤ/pℤ)^×`, e a ordem de `g` (`q`) precisa ser explícita. **l. 447:** escreve `H` quando deveria ser `HH`.
- **Fig. de licenciamento:** `Valid(P, HH(K) + HH(F) ‖ …)` usa `+` em vez de `·`.
- **Notação sobrecarregada:** `N` aparece como nonces, número de cópias, parâmetro do TPoW, tamanho do comitê e iterações do benchmark. `T` aparece como arquivo adulterado, total de tokens, `T(p)`/`T(p,b)` (assinaturas inconsistentes) e conjunto de transações `T(b)`. `R` aparece como reputação e como número de soluções.
- **l. 913:** "Homorphic" é erro de digitação.
- **Benchmarks:** a verificação do GHash (289 ms) leva cerca de 16× a geração (17,6 ms), o que não se explica por um GHash a mais com expansão de chave; vale detalhar o que está incluído. A geração de prova do HH (0,66 ms) leva cerca de 7× a operação HH (0,094 ms), provavelmente por causa da assinatura; vale dizer. Faltam desvio padrão, número de repetições e versão do Go.
- **Tab. 1:** a coluna "Media-agnostic" compara trabalhos de watermarking, que por natureza dependem da mídia, sem mencionar que eles dão rastreabilidade do conteúdo e esta proposta não (§2.2).
- **Resumo e conclusão:** "demonstrated ability for … Byzantine fault tolerance" e "proven persistence" não têm evidência experimental nem formal, e o próprio texto diz que o consenso não está terminado (l. 744).

---

## 5. Correspondência com a formalização em Lean (`docs/formal`)

| Achado | Teorema |
|---|---|
| GHash sem binding | `Paper.gap_ghash_no_binding` |
| Griefing de reputação | `Paper.gap_reputation_griefing`, `Paper.trust_permanent` |
| TD não rastreia o conteúdo | `Paper.gap_untraceable` |
| Sem atribuição de culpa | `Protocol.gap_no_blame` |
| Wrap-around mod q | `HomHash.gap_wraparound`, `gap_wraparound_family` |
| OTP em ℤ vaza | `HomHash.gap_int_otp_leak_low/high` |
| Correção mod q | `HomHash.soundness_exact`, `mod_otp_*` |
| Replay / troca de ativo | `Protocol.gap_replay`, `gap_content_substitution` |
| Fair exchange | `Protocol.gap_unfair` / `fixed_fair` |

Ficaram fora do Lean: o ataque canguru (§2.5), que é um custo computacional, e o viés de commit-reveal do PoDlE (§3.6), que exigiria um modelo probabilístico.

## 6. Prioridades sugeridas para uma próxima versão

1. Retirar ou corrigir o GHash/GCrypt (§2.1).
2. Fazer o provedor assinar `(sessão, assetId, HH(c))` e o recibo incluir sessão, provedor e ativo (§2.3, §3.2).
3. Trabalhar tudo em `ℤ_q`, com chave de 256 bits e grupo ≥ 2048 bits ou EC (§2.4, §2.5).
4. Reescrever TD como "autenticação de licença", ou adotar material por cliente (§2.2).
5. Exigir canal seguro P→C no modelo (§3.3).
6. Ajustar as afirmações de ZK, de "proven persistence" e de BFT ao que de fato é mostrado (§3.1, §3.6).
7. Escrever a funcionalidade ideal UC (já prometida no artigo), usando os teoremas acima como checklist.
