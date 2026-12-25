# Z866 — Three genuine adaptive batches force an almost-everywhere hard unary search family

Dependencies [Z849](cycle849.md) (actual early-data conditional description obstruction), [Z842](cycle842.md) (actual batch-aware extraction and selected repeated-raw property), [E844](../E/cycle844.md) (actual prefix), [Z834](cycle834.md) (common unary solvability model, different premise). This is a complexity-theoretic consequence of a genuine conventional-negative proof with three adaptive batches. It does not assume a particular tensor-factor representation or restricted observer. The consequence is that there exists a single FP unary CNF generator, with infinitely many satisfiable instances, for which every FP unary witness routine succeeds at only finitely many positive indices. In the three-singleton-round case the family can be made positive at EVERY index. Thus a natural *infinitely-often* unary search hypothesis, substantially less demanding in its quantifier pattern than Z834's common eventual-success hypothesis, eliminates every three-batch binary extraction. Neither hypothesis is known here from P!=NP.

## 1. Exact standard complexity premise

Let a unary generator g be a fixed ordinary deterministic FP transducer on 1^M, M>=1, returning an actual legal marked native CNF g(1^M), including possibly an unsatisfiable one. Given such g define its positive domain P_g={M: there exists a genuine original V-valid dense witness of g(1^M)}.

Consider the external premise

    IO-US: for every fixed FP unary generator g with P_g infinite,
           there is a fixed FP transducer h(1^M) such that
           V(g(1^M),h(1^M)) holds for infinitely many M∈P_g.

A weaker variant IO-TUS asks this only when P_g is ALL positive integers, i.e. the FP unary family is promise-always-positive. There is no common set of successes, no eventual success condition, no uniform construction of h from g, and no requirement that h decide which M are positive. The h running time is a fixed polynomial in M, with an arbitrary degree depending on h. In particular this is not a polynomial-time SAT solver on arbitrary binary inputs. Z834's UGS on S=N implies IO-TUS, but UGS on some S need not imply IO-US for families positive only outside S. We do not assert a strict logical separation of these hypotheses; the quantifiers and promises of the present criterion are different.

Equivalently, counterexamples to IO-US are unary FP-generated families positive on infinitely many indices but **almost-everywhere search-hard on their own positive domain**: every FP h returns a verifying witness at only finitely many indices. This is strictly a search formulation; returning arbitrary nonverifying words or correct unsatisfiability verdicts gives no counted successes.

## 2. The genuine short source and a unary padded parameter

Suppose a genuine binary-target universal-FP conventional negative proof has an extracted three-synchronous-batch dialogue (any fixed finite width in each batch). The case q=3 singleton KPT pairs is included. Use precisely Z849's legal actual monitor P_k and Z842's batch-aware source, not a hypothetical chosen trace. The first matching batch checks every available candidate assignment before testing the actual original P_k at its original inclusive Q_k(n)=(n+2)^k. All repeated queries share their actual genuine histories. The refuter R_stream emits the full genuine prefix σ=(E,D, first batch pairs, all first batch genuine replies, second batch pairs) before obtaining second-batch replies. The actual elapsed t_σ on P_k is bounded by

    log₂(t_σ+2) ≤ C (k+1) log₂log₂(k+4)

for a fixed C, with actual code size O(log k loglog k) and binary ordinary target degree representative as in Z849. Its final selected output (F_k,a_k) is a genuine V-positive Q_k-failing physical raw, n_k=|F_k|>k² for all sufficiently large ordinary k. By Z842 it repeats a key from a strictly earlier batch. It cannot be a first-batch key (those keys have size poly(log k), solved by the actual small-input arm). Thus F_k is one of the actual second-batch raw candidates, before their genuine expensive replies have been produced. Write that fixed finite array as F_{2,1}(k),...,F_{2,b}(k) (count candidate positions, even if some raw keys repeat). Unmarked entries are not counted as positive.

Build an ordinary padding map from unary M to numeric k. For example put

    f(k)=(k+2) max(1,ceil(log₂(ceil(log₂(k+4))))),
    k(M)=max{k≥2: A f(k) ≤ floor(log₂ M)}

with a fixed sufficiently large integer A, and use k=2 on the finitely many small M with no such k. This is an actual deterministic polynomial-time unary computation: count M in binary, compute the monotone integer f(k) by ordinary bitlength operations, and scan or binary search k≤floor(log₂ M). Since f(k+1)=O((k+1)loglog(k+4)), for large M

    log₂ M = Θ(k(M) loglog(k(M)+4)),

and every sufficiently large k has a nonempty interval of M mapping to it (f is strictly increasing in k). k(M) tends to infinity. Choose A large enough that t_σ≤M^C' for a fixed exponent (even ≤M apart from small constants). Thus the ordinary g(1^M) may reconstruct the actual literal P_{k(M)}, run R_stream through its actual σ prefix, read all the genuine second-batch candidates, and construct any fixed polynomial-size combination of them, all in ordinary FP in the unary M. It need not compute the eventual selected key or process any actual second-batch reply.

For a selected physical F_k and a possibly arbitrary M with k(M)=k, the literal binary representation of M has length O(k loglog(k+4))=o(k log(n_k+2)). This is important: we do not need a specific canonical M where an i.o. h is known to succeed. The actual program-search monitor can guess the short *binary* description of that successful M and do the actual unary expansion within genuine subcritical time.

## 3. A single product generator covers all possible selected positive second-batch keys

For each sufficiently large k let B(k) be the set of indices j∈{1,...,b} for which F_{2,j}(k) is a genuine positive marked native CNF. It is nonempty by the previous exact selected-key property. It may be entirely uncomputable in the desired time to determine its true elements or size; the generator below does not attempt to determine them.

Let p be the largest cardinality occurring for infinitely many k among the finite possibilities |B(k)|. Then for all sufficiently large k, |B(k)|≤p. By finite pigeonhole choose a fixed subset S⊆{1,...,b} of size p with B(k)=S for infinitely many k. S is a finite ordinary constant in the generator; its existence here is sufficient, and no effective general way to find S from an arbitrary proof is claimed. In particular p≥1.

Define g_S(1^M) to compute the actual prefix at k(M) and take a disjoint variable-renamed conjunction of all second-batch candidates with indices in S. If any such candidate is unmarked/malformed, use a fixed contradictory native CNF instead. For the valid marked candidates, use their actual maximum names and offsets: shift each variable index by the sum of maximum indices of earlier members of S, preserving signs and clause structure. This is an actual polynomial-time construction in the explicit sizes, including writing the real unary variable strokes. Empty conjunctions and empty clauses need no special oracle; empty conjunction has zero maximum name, empty clause remains unsatisfiable. Fixed-width framing and variable offsets are ordinary explicit metadata that the witness decoder can recompute from σ. A verifying dense assignment of the product restricts on each original block, with exactly that candidate's original maximum-name width, to a genuine V-valid dense assignment of that candidate. Repeating a raw at multiple array positions is harmless: independent renamed copies simply impose the same satisfiability requirement twice. These are standard SAT product facts on the exact original raw grammar, not advice or an altered checker.

The family g_S is ordinary FP on unary M. It is positive for infinitely many M, because S=B(k) infinitely often and each such k has at least one corresponding M. More importantly whenever g_S(1^M) is positive at sufficiently large M, S⊆B(k(M)); since |B(k(M))|≤p=|S|, we have B(k(M))=S. Therefore the genuine selected failure raw F_k belongs to a position in S, regardless of which checking assignment the actual later proof term selects. This max-recurring-cardinality step is what lets one fixed conjunction generator handle wider synchronous batches without computing SAT or requiring any common i.o. success set.

## 4. Any i.o. witness solver gives an actual clock contradiction

Fix any ordinary FP unary transducer h. Suppose for infinitely many M,

    V(g_S(1^M),h(1^M)).

These M are unbounded; hence k=k(M) is unbounded. On all sufficiently large such M the actual selected F_k is one of the S positions. Consider the ordinary decoder program containing fixed h, g_S logic, fixed S, and the particular binary literal M. Its input is exactly the actual Z849 data=(P_k,bin k,F_k,σ). Perform the following genuine finite operations:

1. Check k(M)=k and recover the product raw and offsets from the actual supplied σ (or compute g_S by the same actual unary prefix generator).
2. Write the actual 1^M, run the fixed ordinary h on it, and check the returned product witness using original V.
3. Compare the actual physical F_k with the original second-batch raws at positions in S, choose the first literal match, restrict the dense product witness to that original block, and verify by original V on F_k. Return the genuinely verifying dense assignment if there is one; otherwise return failure.

All these operations are polynomial in M+|data| plus the explicit product size (itself polynomial in M+|data|). The fixed decoder has one constant polynomial degree, even if h's degree is very large. The actual ordinary program description length including M and framing is O_h(log M+loglog M+1). Universal interpreter overhead is a fixed polynomial. Since n_k>k² and log |σ|=O(k loglog k), writing L=k log₂(n_k+2) gives

    log M = O(k loglog k)=o(L),
    log |data| = O(log(n_k+2)+k loglog k)=o(L).

Therefore that literal program has length o(L) and genuine elapsed time 2^{o(L)} on actual data for every one of the successful indices with large enough k. Z849 enumerates all such binary descriptions through length r=floor(γ k floor(log₂(n_k+2))) and runs each for 2^r actual universal elementary steps, within its original inclusive Q_k native budget. For sufficiently large successful indices the decoder fits both budgets and produces a genuine verifying assignment. By Z849's actual monitor proof, P_k would append and halt with that verified word within Q_k(n_k), contradicting the selection of its genuine Q_k failure. Neither the whole actual later dialogue nor any actual second-batch chronology is obtained by the decoder. The only guessed information is a short numeric unary *parameter* for the fixed i.o. solver, checked by original V.

This contradiction applies to each fixed h individually. Hence every such h succeeds on g_S at only finitely many M. We have proved:

**Theorem.** A genuine conventional negative binary universal-FP proof with a three-synchronous-batch actual extraction forces failure of IO-US, witnessed by a single FP unary actual native CNF family. Thus under IO-US no such proof exists. If the three batches are singletons (or just the second batch is a singleton), the unary family is satisfiable at every sufficiently large M, because that unique second-batch key is the genuine selected positive failure. Replacing the finitely many small exceptional M by a fixed positive CNF gives an always-positive g; no h can succeed infinitely often on it since finite modifications do not affect the contradiction. Thus a genuine three-singleton proof forces failure of even IO-TUS.

The proof does not require the i.o. routine to work on all members of all generating families, and it works for arbitrarily large fixed polynomial degree of that routine. The exponent-relative budget is obtained by actual padding plus conditional program search, not by assuming the h belongs to the original native clock degree k on arbitrary inputs. No claim that IO-US or IO-TUS follows from P!=NP.

## 5. Standard exponential-time relation consequence

A binary form of the above theorem may help distinguish it from standard constructive refuters. Map any binary x to the positive integer M whose canonical binary representation is 1x; this is a bijection, with M∈[2^{|x|},2^{|x|+1}). Let

    R(x,w) iff V(g_S(1^M),w).

It is an explicit search relation with witness lengths ≤2^{O(|x|)} and deterministic verification in 2^{O(|x|)} time on such bounded-length witnesses (longer witnesses rejected by the actual width requirement, an implementation can stop after that bound). Its existential domain is infinite; in the singleton second-batch case it can be made total. If a deterministic binary transducer taking 2^{O(|x|)} time produced an R-valid witness for infinitely many x, its unary counterpart on 1^M would recover x in poly(M), run that transducer in poly(M), and violate §4. Thus any genuine three-singleton conventional negative extraction gives a **total exponentially balanced search relation, deterministic exponential-time verifiable, with no deterministic exponential-time search succeeding on infinitely many inputs**. For wider batches this relation is partial with infinite domain and the analogous hardness restricted to that domain.

This consequence is about actual witness extraction, not decision of the total relation's existential language (which is trivial for a total relation). In particular E=NE as a decision-class equality is not asserted to resolve this search relation: an exponentially long witness prefix cannot automatically be handled by E-time self-reduction on that enlarged input. Likewise existing P!=NP-only constructive witnessed SAT refuters give, for each fixed solver, some efficiently computable witnessed hard examples, not this one unary family defeating every fixed unary witness solver, nor this almost-everywhere search-hardness in its own index parameter. No novelty claim about the broader study of unary/total search classes.

## 6. Scope and optional higher-depth resource tradeoff

For any fixed r>=3 genuine synchronous batches, if the selected positive failure first appears among candidate positions through batch r-1, Z842 gives the actual repeated-key property. The entire candidate-production prefix through that batch costs at most 2^{O((k+1)^{r-2} loglog k)} on the short monitor. One can repeat the fixed-subset maximal-positive-cardinality construction over all those candidate positions (not just batch two), and use unary padding with log M=Θ((k+1)^{r-2} loglog k). The fixed decoder need not read the extra prefix inside the original monitor data: it can actually recompute the whole required prefix by the external evaluator from binary k, at this padded cost, stopping before the final-batch replies. It has the selected physical raw F_k already. This recomputation is subcritical if the following holds eventually on the actual monitored selected failure family:

    (k+1)^{r-3} loglog(k+4) = o(log(n_k+2)).

Indeed the padded log runtime and description length are then o(k log n_k), while the actual Z849 first-two prefix remains subcritical exactly as before. Therefore such an extracting proof either forces failure of IO-US or cannot have that eventual selected-raw growth. The three-batch case is unconditional as a consequence about proof existence because n_k>k² forces the displayed growth for r=3. Larger depths do not enjoy it automatically: the selected raw might be much smaller than earlier large candidate histories. This observation is a proof-specific conditional resource tradeoff and not an exclusion of arbitrary r>=4.

All literal sources, actual ordinary binary degree parameters, first-terminal replies and original Q_k time checks remain those of Z842/Z849; no engineered clock, accepting-only model, compressed fake chronology, or oracle search is used. No unconditional P!=NP-only conventional independence or arbitrary three-batch nonproof is established. The new requirement is a standard almost-everywhere unary search-hardness consequence of a putative proof, rather than another restricted easy class of its checking words.

Finite control [unary866.py](../../experiments/unary866.py) checks 2,046 exact padding-map interval boundary decodes, and actual disjoint-renamed native CNF products (including empty components, repeated raw keys and sparse names). PASS: 66 product-positive and 284 product-negative fixtures, with 132 actual verifying dense restrictions; small negative products are also exhaustively checked. This validates the concrete padded parameter and native conjunction/restriction component, not the hypothetical proof or universal self-monitor theorem.
