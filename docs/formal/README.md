# Análise formal do protocolo (Lean 4)

Formalização em Lean 4 (com Mathlib) de aspectos do protocolo PDPR (entrega de
conteúdo cifrado com mediador), descrito em `docs/diagrams/*-pdpr-seq.drawio`,
`docs/diagrams/ideal-model*.drawio` e `docs/prototypes/hh_pdpr.sage`, e do
handshake e do canal seguro implementados em `network/`.

```bash
cd docs/formal
lake exe cache get   # baixa o Mathlib pré-compilado (evita horas de build)
lake build
```

Toolchain: `leanprover/lean4:v4.37.1`, Mathlib `v4.37.1`. Não há `sorry`; os teoremas usam
no máximo os axiomas padrão (`propext`, `Classical.choice`, `Quot.sound`).

## Estrutura

| Módulo | Conteúdo | Usa Mathlib |
|---|---|---|
| `HomHash`, `Protocol`, `Channel`, `Paper` | gaps do protocolo, do artigo e da implementação (modelo em `ℤ`, que reproduz os erros do protótipo) | não |
| `Mathlib/HomHashZMod` | protocolo corrigido em `ZMod q` sobre um grupo genérico: homomorfismo, injetividade, soundness exata, **sigilo perfeito como igualdade de `PMF`**, **simulador do mediador** | sim |
| `UC/*` | framework estilo SUC, `F_PDPr`, protocolo π_HH, simulador e prova de emulação (ver abaixo) | sim |
| `PQ/*` | variante pós-quântica com hash em reticulado (Ajtai/SIS) e emulação aproximada (ver abaixo) | sim |

## Prova de segurança simulation-based (UC/SUC)

**Relatório para leitura humana:** [`report/report.pdf`](report/report.pdf) (em inglês).

Resultados principais (todos sem `sorry`; `#print axioms` mostra só `propext`,
`Classical.choice` e `Quot.sound`):

* **`PDPrHH.emulates`**: o protocolo revisado π_HH, no modelo híbrido com canal seguro
  ideal, assinaturas ideais e ledger publicamente verificável, **emula perfeitamente**
  `F_PDPr` para **todo padrão de corrupção estática**, inclusive coalizões.
* **`emulates_multi_session`**: o mesmo vale para qualquer número de sessões em
  paralelo, cada uma com o próprio padrão de corrupção.
* **`emulates_compose`** / **`emulates_in_context`**: teorema de composição. π_HH pode
  substituir `F_PDPr` dentro de qualquer protocolo maior (com número limitado de
  chamadas por ativação), e as garantias se mantêm.
* **`no_simulator_without_key_check`**: sem a verificação da chave pelo cliente (como no
  artigo original), **nenhum** simulador existe se o mediador estiver corrompido.
* **`safe_transfer`** e corolários: propriedades de segurança de `F_PDPr` valem no
  protocolo real. São elas `real_correct` (cliente honesto só recebe conteúdo do
  catálogo), `real_blame_sound` (nenhuma parte honesta é culpada) e `real_fair` (com
  mediador honesto, prova de entrega ⇔ conteúdo entregue).
* **`real_complete`**: com todos honestos, a execução honesta entrega `m` ao cliente e a
  prova ao provedor com probabilidade 1.
* **Ledger imperfeito** (`UC/Ledger`, `UC/PDPrHHLedger`), no espírito do `G_ledger` de
  Badertscher–Maurer–Tschudi–Zikas: o adversário escolhe quando e em que ordem as
  entradas entram na cadeia e quando cada leitor as lê, e `sync` modela a *liveness*.
  `real_ledger_emulates` (emulação sobre o ledger, por composição),
  `real_ledger_correct` e `real_ledger_blame_sound` (valem para qualquer atraso, ordem e
  defasagem), `ledger_atomic` (com partes honestas, prova e conteúdo estão na mesma
  entrada), `ledger_fair_prefix` (antes da sincronização, quem leu a sua parte sabe que a
  do outro já está na cadeia) e `ledger_fair_after_sync` (depois de `sync`, prova lida ⇔
  conteúdo lido). Ou seja, a justiça vira **justiça a prazo** e depende de a liquidação
  ser **uma única transação**.

O simulador é restrito por tipos: não vê o estado de `F`, não produz saídas de partes
honestas e só envia entradas a `F` em nome de partes corrompidas.

| Módulo | Conteúdo |
|---|---|
| `UC/Basic` | máquinas reativas probabilísticas, ambiente, execução, emulação perfeita |
| `UC/Emulation` | critério de mapa de estados ⇒ emulação; alcançabilidade via mapa |
| `UC/Ideal` | mundo ideal: funcionalidade + simulador + roteamento; origem das saídas |
| `UC/Safety` | transferência de propriedades de segurança do ideal para o real |
| `UC/MultiSession` | composição paralela de sessões |
| `UC/Composition` | teorema de composição (troca de sub-rotina) |
| `UC/View` | emulação preserva a visão inteira do ambiente |
| `UC/FPDPr` | `F_PDPr` e suas propriedades: `fair`, `correct`, `blame_sound`, `confidential` |
| `UC/PDPrHH` | protocolo real π_HH e simulador |
| `UC/PDPrHHMap` | mapa de estados real → (F, S) |
| `UC/PDPrHH{Inv,CommAdv,CommParty,Pres}` | invariante, comutação e preservação |
| `UC/PDPrHHProof` | teorema principal |
| `UC/PDPrHHMulti` | múltiplas sessões |
| `UC/PDPrHHNegative` | resultado negativo (verificação da chave é necessária) |
| `UC/PDPrHHConsequences` | garantias no protocolo real |
| `UC/PDPrHHComplete` | completude da execução honesta |
| `UC/PDPrHHCompose` | π_HH dentro de um protocolo maior |
| `UC/Ledger` | ledger com ordem adversarial, leitores defasados e `sync`; emulação, invariante das entradas, transferência de segurança |
| `UC/PDPrHHLedger` | π_HH sobre o ledger: correção, culpa, atomicidade, justiça a prazo |

Mudanças no protocolo exigidas pela prova (sem alterar a interação dos usuários):
aritmética em `ℤ_q` com `k` uniforme; assinatura do provedor `σ_P = Sign_P(HH(c))`; o
**cliente confere a chave liberada** (`HH(c) = HH_aid · HH(k)`); e o ledger publica
`(k, HH(c))` e é publicamente verificável, de modo que um mediador corrompido não publica
liquidação inválida nem culpa falsa.

## Variante pós-quântica (`PQ/`)

Shor quebra `g^m` no catálogo, ECDSA e ECDH. Assinaturas e canal trocam por ML-DSA/SLH-DSA e
ML-KEM, e continuam atrás da interface do modelo híbrido. O hash do catálogo vira
`H(x) = A·x mod q` (Ajtai), que continua homomórfico, então o fluxo de mensagens não muda.
Duas mudanças são necessárias:

* **noise flooding**: `k` uniforme na caixa `[-B,B]^L`, conteúdo curto (`‖m‖∞ ≤ M`);
* **checagens de norma**: chave curta (mediador e cliente) e ciphertext curto (cliente).
  Sem elas o estouro modular volta (`no_norm_check_attack`).

| Módulo | Conteúdo |
|---|---|
| `UC/Distance` | distância ℓ₁ (`dist₁ = 2·TV`), emulação aproximada, mapa de estados aproximado (erro `n·δ`), *identical-until-bad* |
| `PQ/Lattice` | `H_A`, SIS, `binding_to_SIS`, `no_norm_check_attack`, `flood_bound` |
| `PQ/PDPrL` | protocolo π_L sobre um esquema abstrato, híbrido, evento ruim (`Bad`, `pcBad`), simulador |
| `PQ/PDPrL{Map,CommAdv,CommParty,Pres}` | mapa de estados, comutação (exata, exceto a provisão a cliente corrompido: `δ`) e preservação |
| `PQ/PDPrLProof` | `real_close_ideal`, `bad_kernel` |
| `PQ/PDPrLLattice` | instância: `lattice_good` (`δ = L·M·2/(2B+1)`), `lattice_bad_SIS`, `lattice_close_ideal` |

**Teorema** (`real_close_ideal`): para **todo** padrão de corrupção estática, todo ambiente
`Z` e todo horizonte `n`, `dist₁(real, ideal) ≤ 2·Pr[Bad] + n·δ`. `Bad` tem duas partes:

* com provedor honesto, o mediador corrompido libera uma chave `k' ≠ k` que passa nas
  checagens;
* com provedor corrompido e cliente honesto (`pcBad`), o conteúdo `c − k` que o cliente
  aceitaria não é curto, ou difere do conteúdo já entregue.

Num estado alcançável, e com catálogo gerado honestamente, `Bad` dá um vetor não nulo no
núcleo de `A`: `k − k'` ou `(c − k) − m` com `m` curto. Isso é uma solução SIS de norma
`2M + 2B` (`bad_kernel`, `lattice_bad_SIS`).

## Consenso: votação do PoDlE (`Consensus/PoDlE.lean`)

Etapa de proposta e votação: comitê com tokens comprometidos, bloco aceito com 2/3 dos
votos ponderados por tokens.

* **`accountable`**: dois resultados diferentes com 2/3 do **peso total do comitê** na
  mesma altura implicam que ≥ 1/3 do peso assinou votos conflitantes (evidência
  punível, como no Casper FFG). **`safe`**: com < 1/3 bizantino, isso não ocorre.
* **`consistent`** / **`accountable_chain`**: se o comitê de cada altura é determinado
  pela cadeia já finalizada, o nó honesto vota uma vez **por altura** e todo comitê tem
  < 1/3 bizantino, as cadeias finalizadas de dois observadores são sempre comparáveis,
  para qualquer atraso de rede.

Contraexemplos verificados por `decide`, **sem nenhum nó bizantino**:

| Teorema | Regra do artigo que falha |
|---|---|
| `gap_received_quorum` | 2/3 contado sobre os votos recebidos: uma partição aceita dois blocos |
| `gap_local_committee` | comitê calculado pelas revelações recebidas por cada nó: visões diferentes, comitês disjuntos, blocos diferentes |
| `gap_revote` | um voto por época, sem travamento: bloco aceito por um observador e "ignorado" por outro é trocado na época seguinte |
| `gap_capture` | `N` maiores compromissos: adversário com 4/13 dos tokens ocupa o comitê inteiro |
| `gap_fork_choice` | fork pela soma de tokens dos votantes pode descartar um bloco aceito |

### PoDlE com travamento (`Consensus/PoDlELock.lean`)

Cada altura passa por rodadas (as épocas) com pré-voto e pré-commit, como no
Tendermint. Quem pré-commita `b` fica travado em `b`; só pré-vota outro bloco se houver
uma *polka* (2/3 de pré-votos) para ele numa rodada igual ou posterior à da trava. As
regras são restrições sobre os votos assinados (`Rules`).

* **`lock_safe`**: com < 1/3 bizantino, dois observadores nunca finalizam blocos
  diferentes na mesma altura, para qualquer atraso e qualquer número de rodadas.
* **`live`**: numa rodada boa (forjador honesto que propõe o bloco da polka mais recente
  que viu, e mensagens honestas entregues nos prazos), todo honesto finaliza o bloco
  proposto.
* **`chain_consistent`**: com comitês fixados pelo prefixo finalizado, cadeias finalizadas
  são comparáveis.

Correções sugeridas: quórum sobre o peso do comitê; comitê fixado por dados já
finalizados (compromissos publicados numa época anterior); um voto por altura, com
travamento estilo Tendermint para a *liveness*; sorteio ponderado (estilo Algorand)
em vez dos `N` maiores; punição de votos duplos; regra de fork que nunca descarta um
bloco finalizado.

## Modelagem

`HH(x) = g^x mod p` com `g` de ordem `q`. Como `x ↦ g^x` é um isomorfismo `ℤ/q ≅ ⟨g⟩`,
`HH` é modelado pelo expoente reduzido, `hh x = x % q`. Isso não perde
generalidade para propriedades algébricas, mas a hipótese de logaritmo discreto
não entra no modelo. Mensagens e assinaturas são modeladas simbolicamente: só o
dono produz a própria assinatura.

## Gaps encontrados

| # | Gap | Onde | Teorema |
|---|-----|------|---------|
| 1 | **Estouro modular**: `E' = K + F + q·t` passa na verificação do mediador, e o cliente decifra `F + q·t ≠ F` (a decifração é em ℤ). Arquivos maiores que `q` sempre caem aqui. Conferido numericamente com o grupo RFC 3526 do `.sage`. | hh-pdpr, sage | `HomHash.gap_wraparound`, `gap_wraparound_family` |
| 2 | O "OTP" em ℤ do protótipo (`K ∈ [1,2^256]`, soma sem redução) vaza `F`: nos extremos de `E`, revela `F` por inteiro. | sage | `gap_int_otp_leak_low/high` |
| 3 | O mediador recebe `K` em claro, então quem tiver `K` e `E` tem `F`. O mediador precisa ser confiável *para sigilo*, e o modelo ideal não diz isso. | hh-pdpr, homhash, fhe | `gap_mediator_learns` |
| 4 | Reusar `K` (entre arquivos ou clientes) dá `E₁ − E₂ = F₁ − F₂`. | hh-pdpr | `gap_key_reuse` |
| 5 | `HH(F)` é público e determinístico, o que permite ataque de dicionário quando `F` tem baixa entropia ou está num catálogo. | hh-pdpr ("HH(F) publicly known") | `gap_dictionary` |
| 6 | **Não é fair exchange**: o recibo `Sign_C(HH(E))` vai para o provedor *antes* de `K` chegar a alguém. Se o provedor parar ali, fica com o recibo e o cliente nunca recebe `K`. | hh-pdpr, homhash | `Protocol.gap_unfair` |
| 7 | **Sem não-repúdio de origem**: o provedor nunca assina o que enviou. "Cliente honesto e provedor trapaceiro" e "provedor honesto e cliente trapaceiro" dão ao mediador a mesma visão, então nenhuma regra de julgamento acerta o culpado nos dois casos. | hh-pdpr | `gap_no_blame` |
| 8 | **Replay**: o recibo não contém `r`, arquivo, provedor nem timestamp, e é aceito em qualquer sessão. | hh-pdpr | `gap_replay` |
| 9 | **Troca de conteúdo**: o recibo de um `E` vale para *qualquer* `F₂` do catálogo (o provedor usa `K' = E − F₂`), e o mediador aceita. | hh-pdpr | `gap_content_substitution` |
| 10 | Handshake sem sigilo futuro: segredo `= ECDH(eph_S, static_D)`. Com a chave de longo prazo de D, todas as sessões gravadas ficam legíveis. | `handshake.go` | `Channel.gap_no_forward_secrecy` |
| 11 | O HKDF se esgota (8160 B): depois de 168 selagens, `Update` falha em silêncio e chave, IV e `seq` se repetem. Isso dá keystream OFB reutilizado e replay. As confirmações consomem o mesmo fluxo. | `gossipseal.go` | `gap_hkdf_exhaustion`, `gap_keystream_reuse` |
| 12 | A "recuperação" de `seq > current` roda antes de checar o MAC: um pacote forjado faz a próxima mensagem honesta fechar a conexão (DoS). `Type` e `SessionId` também ficam fora do MAC. | `gossiptunnel.go` | `gap_unauth_resync_dos` |

### Gaps específicos do artigo JBCS 2025 (`Paper.lean`)

Veja `docs/analise-jbcs-2025.md` para a análise completa.

| Gap | Teorema |
|-----|---------|
| GHash/GCrypt: o erro `c_ε` vem do provedor, então não há binding nenhum | `Paper.gap_ghash_no_binding` |
| Cliente desonesto zera para sempre a reputação `T(p)` de um provedor honesto | `Paper.gap_reputation_griefing`, `trust_permanent` |
| Detecção de traidores: o segredo entregue é igual para todos, então o vazamento não é rastreável | `Paper.gap_untraceable` |

### Correções provadas

* `HomHash.soundness_exact`: com blocos canônicos `0 ≤ F < q` e decifração em `ℤ/q`, passar na verificação implica recuperar exatamente `F`.
* `HomHash.mod_otp_exists_key` / `mod_otp_key_unique`: em `ℤ/q`, cifrar é uma bijeção sobre as chaves (sigilo perfeito com `K` uniforme).
* `Protocol.fixed_fair`: se a prova de entrega é um atestado do mediador emitido atomicamente com a liberação de `K`, então `provHasProof → clientHasK` em todo estado alcançável (supondo M honesto e o canal M→C confiável).
* `Channel.fixed_forgery_inert`: checar o MAC antes de mexer no estado torna pacotes forjados inertes.

## Gaps só descritos (sem formalização ainda)

* **Modelo ideal × protocolo real** (`ideal-model-seq.drawio`): a funcionalidade gera `k` e entrega `(r, k)` ao provedor, mas no protocolo real é o provedor que escolhe `K`. Faltam ainda as corrupções (em especial do mediador, que no real aprende `K`), o comportamento em abort ou falha de verificação (só existe `(OK, r, k)`), uma saída de "prova de entrega" e a explicitação do vazamento `|m|` ao simulador.
* **Variante FHE**: o diagrama escreve `E(H(F)) = H(E(F))`, mas `H` aplicado ao texto cifrado não é `Eval(H, E(F))`, e o cliente só envia `H(E(F))`, sem dados para o mediador avaliar. Além disso, o mediador decifra com `K` e com isso aprende `K`.
* **Variantes homhash / homhash-improved**: o mediador precisa de `H(N)` ou de `GHash(K, Ke)`, então recebe a semente ou a chave e herda os gaps 3, 6–9. A notação `G(C, Ce)` contra `GHash(C, Ce)` está inconsistente.
* **Handshake (implementação)**: `Hello` é aceito sem verificar a assinatura, e em `receiveHandshake` os erros só vão para o log e a execução continua (por exemplo, com `answerMsg` vazio). O `Accept` assina o segredo bruto do ECDH em vez de um transcript (identidades, nonces, `ephPub`), e `Answer` não inclui a identidade de D.

## Próximos passos sugeridos

1. Emulação computacional (com versão computacional do teorema de composição), para
   instanciar canal, assinaturas e ledger com primitivas reais.
2. Corrupção adaptativa.
3. Ligar o modelo simbólico de `Protocol.lean` à implementação em Go.
4. PQ: custo (tempo) da redução ao SIS, parâmetros concretos e implementação.
5. Ledger: relógio e prazos (timeouts), descarte de transações, e a prova de que
   TPoW/PoDlE realizam o ledger (propriedades do *backbone*).
6. PoDlE: probabilidade de rodadas boas (sorteio do forjador, estabilização da rede),
   sorteio ponderado e limites de concentração para derivar "< 1/3 por comitê" de uma
   hipótese global.
