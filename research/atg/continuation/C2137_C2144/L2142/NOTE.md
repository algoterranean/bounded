# L2142 — Exact transition-cocycle contracts eliminate genuine whole-history scans

## 1. Result and source relevance

ROOT2135 relaxes deterministic sign forecasts to short relational certificates; L2134/ROOT2127 remove global palette and total touched-block limitations. Their remaining obstruction is actual ordinary proof terms that compute over complete genuine high-rate native records, not just a few compact observed fields. Here is a different actual source normalization mechanism that **does not bound how many physical history rows the source reads**.

For the actual original five-tape marked decision machine and G2012 monolithic Q realization, consider fixed ordinary source operations scanning all consecutive physical transition rows and aggregating local transition feature vectors (e.g. parity of requested action types, scanned symbols, control features). There is a uniform polynomial-time algorithm on the **literal actual transition table**, not on its huge history, computing the maximal linear subspace of such aggregates that is determined by the initial and actual terminal state on every terminating transition-graph path. Accepted source folds can be replaced by compact public values obtained from e and the assumed terminal sign. Proof is a genuine prefix-relative equality on actual valid Q; no expensive menu of private history values, no hard evaluator reconstruction.

We also give noncommutative invertible matrix-product version: exact local transport can be discovered/verified in polynomial time on the actual transition graph, and the ordered product over all genuine physical transitions telescopes to a public endpoint matrix. This is a concrete algebraic (finite-field / tensor-composable transport) contract, not a statistical approximation or generic trace compression. Actual packed Q control replays use full original chronological traces, not a projected replacement checker. A verified source composed of public fields, exact marked witness fields, prior-validity rewrites and these certified folds meets compact/certificate-relative PH-only exclusion hypotheses of ROOT2135/ROOT2127, with ordinary key-size and field certificate requirements. No unrestricted ordinary W normalization, full PV₁ independence, or D-positive model.

## 2. Original actual table and physical record

The historical five-tape machine N (C1201/native_wrapper1130.py) has q nonterminal states 0,...,q−1 and two terminal states q (YES) and q+1 (NO). Every transition is determined by (state s, input symbol a∈{0,1,2,3}, five scanned work symbols w∈{0,1,2}^5). Each literal serialized table contains exactly q·4·3^5 rows, each with destination state and actual eleven actions (five written symbols, input move, five work moves). Parse and validate all row/header bits. The table size pays enumeration of every possible local scan combination. No hidden high-rate transition oracle.

G2004 packed_q.py encodes old physical trace including state dictionary and actual one-hot state/input-head/work-head fields and complete work tapes at every t=0,...,T. It checks initial state=0, all zero work tapes/head positions, each actual scanned symbol and corresponding literal table row, actual full next configuration including head boundary behavior, all earlier states nonterminal, and final state q or q+1 matching exact yes bit. G2012 outer.py gives chosen actual monolithic five-frame Q packet (elapsed, sign, packed physical trace, capped clock, separate marked assignment); actual guard behavior unchanged. This note concerns the same Q and binary marked representation, not a standard-equivalent alternative. On a genuine marked-raw passing packet, the transition sequence is a genuine path in the actual literal table graph with initial 0 and terminal dictated by sign. The exact original Q separately checks clock and YES actual marked witness / NO submitted-invalid as before.

An ordinary FP source can implement the following whole-record scan: decode actual framed packet, traverse all original consecutive physical rows, read the current state/scanned symbols and lookup corresponding exact literal table row (or use local actions verified equivalent by Q), accumulate specified local feature f of that edge. Runtime polynomial in **explicit packet length and e length**, possibly exp in d on actual code; hence this is a legitimate ordinary FP source operation but not automatically a cheap compact forecast. If the source has a whole-record function of this specific scan form, the contract below removes its private dependency. A malformed packet may return arbitrary deterministic default; valid-prefix rewriting needs equality only on actual Q. Canonical guard packet uses its registered separate branch; no genuine physical scan asserted for guard.

## 3. GF(2) transition cocycle discovery

### Graph and exact feature map

Form directed multigraph G of actual table rows. Vertices states 0,...,q+1. Every local scan row for nonterminal state s is an edge e:s→v with specified label (a,w,actions). Parallel edges retained, even if same endpoints. No outgoing edges from terminal states. Restrict to G_live: vertices reachable from 0 and from which at least one terminal is reachable in this directed graph; retain every edge joining such vertices. Compute graph reachability by ordinary BFS on explicit rows. Every actual genuine terminal run stays in this graph. Some retained edges may not be realizable from any true work tape (or time clock) sequence. The condition is intentionally robust to all graph paths, not a claim exact characterization of all feasible native runs. Dead components are irrelevant; if no reachable terminal, no genuine marked-raw passing Q.

Let f(e)∈F₂^p be an explicitly evaluated fixed ordinary polynomial-time local feature vector on each table row plus retained public inputs if needed (literal e, actual queried raw, public compact parameters). Examples requested write/move bits, scan symbol characteristics, control transition classes, cross-products of local action labels defined in a fixed feature map. Features must be based on data known from table row or cheap retained public data; an unretained long tape-content function is not covered. Feature count p polynomial in public code/compact parameters. A source aggregate is vector

    S(H)= Σ_{j<T} f(e_j)   over actual history H, all additions in F₂,

and the source may use linear combinations λ·S or arbitrary nonlinear downstream arithmetic **of the verified endpoint-determined coordinates**. Requested head move from a table row is not necessarily actual displacement at saturating boundary; this note uses the exact feature as registered, not silently converts requested action to displacement.

### Construct vector path potentials and residuals

Choose one directed spanning path from 0 to each live state, using a directed BFS tree. Define R(0)=0 in F₂^p and R(v) as xor of feature vectors along its chosen tree path. For every live row edge e:u→v define

    δ_e = f(e) + R(u) + R(v).

Let C=span_F₂{δ_e : e live}; compute its basis by Gaussian elimination on explicit residual rows. Let C^⊥={λ : λ·δ_e=0 for all live edges}. Compute annihilator basis by linear algebra. This is polynomial in actual table size and feature width; every potential is p bits and every edge checked. No expensive history used.

**Exact graph-path theorem.** For any graph path from 0 to live state v,

    S(H) ∈ R(v)+C,

because Σ f(e_j)=Σ(R(s_j)+R(s_{j+1}))+Σδ_ej telescopes to R(v)+Σδ. In particular for λ∈C^⊥ and every actual valid Q history,

    λ·S(H)=λ·R(q if YES else q+1).

Conversely suppose scalar aggregate λ·S takes a single value on all directed graph paths from 0 to each given reachable terminal (each terminal may have different value). For any live edge e:u→v, compare chosen 0→u path followed by e with chosen 0→v path. Append the same directed v→terminal path, which exists by liveness. Both are paths to same terminal, so their sums coincide. Cancel common suffix; difference is exactly λ·δ_e, hence zero. This holds for every edge, so λ∈C^⊥. Thus the computed subspace is **exactly** the maximal vector space of linear full-history aggregates determined by endpoint on *all terminating paths in the actual transition graph*. It can be smaller than the space determined by physically realizable executions with particular inputs, since some graph paths impossible; no completeness relative to that more restrictive set is claimed.

Consequently rank(C) measures the number of remaining unconstrained cycle-feature coordinates in this table-path abstraction. The endpoint invariant projection may be high dimensional even if source computes whole long scan; keep a basis of C^⊥ and checked projection of any used λ into it. Do not conclude low rank(C) by itself hides coefficients: even one uncertified residual parity may expose a densely dependent hard output. Only the exact checked annihilator (or separately certified residual values) can be redacted.

This discovery goes beyond manually supplied telescope weights. If source gives λ, membership checked automatically. If source outputs feature-linear combinations, compute maximal public quotient and reject any unsupported used coordinate. A source compiler may substitute those endpoint formulas in verified original term, preserving all passing dialogues by ROOT2127. If source term uses several such scans and arbitrary FP arithmetic of their certified values, retained public code/input/sign and complete genuine marked assignment, compact state can evaluate downstream term in polynomial charged time. It never scans huge trace.

## 4. Noncommutative transport over invertible matrices

Let every live edge e:u→v carry matrix A_e∈GL_k(F) for a fixed finite field (e.g. F₂), k polynomially bounded and each label computable from literal table row and charged public data. Source fold multiplies matrices in chronological order as left action:

    Product(H) = A_{e_{T−1}} ... A_{e_0}.

Discover potentials P(0)=I and P(v)=ordered transport along chosen directed BFS tree path. Check for every live edge

    A_e P(u) = P(v).

All matrix operations, invertibility checks and per-edge comparisons polynomial in literal table size and k, without accessing actual physical history. If checks pass, ordered product along every 0→v graph path equals P(v) by induction, hence actual source scan yields P(q or q+1) on genuine Q. If all graph paths to each terminal have same product, compare two paths to v followed by same directed suffix to terminal; common suffix product invertible, cancel to infer same path product to v and then local equation for every edge. Thus for invertible labels the checked graph potential criterion is exact for endpoint-invariant ordered products on all terminating graph paths. This proof does not commute matrices or assume scalar parity. For noninvertible labels, local transport still gives a valid sufficient contract if a suitable potential is provided, but converse cancellation is not claimed.

This is a gauge/coboundary-style finite-dimensional transport decomposition on the actual native transition graph. The algebraic relation can certify a global noncommuting fold over all physical rows using only local polynomial matrices; it naturally extends to tensor-product representations with checked explicit dimensions, without constructing enormous tensor powers. No claim that arbitrary A_e admit such a potential; reject actual failing edge equation.

Integer additive version similarly uses f(e)∈Z^p, chosen tree potentials and residuals over Q or finite modulus. Exact telescoping of integer combinations with all residual products zero is sound. An optional constant-rate term w(e)=phi(v)−phi(u)+λ adds λ·T; this is useful ONLY if actual elapsed T is itself a certified compact retained field derivable without hidden history leakage (e.g. data-oblivious verified schedule). We do not assume T known in that way here. No hidden proof of generic native timing normalization.

## 5. Actual source-relative contract and PH-only route

For each stage W_i containing a recognized full-trace fold as above, supply:
- exact original FP operation / source-relative equality showing its private packet processing is the registered fold, including actual parsed row-local feature expression and argument orientation (or a checked implication from earlier Q as in ROOT2127/ROOT2135);
- actual literal e table, charged public fields, known normalized feature map, and table solver/certificate producing endpoint formula. This may be deterministic generated potential or a short relational certificate with all edge equations checked. A guessed potential satisfying every required edge is sound; difference between valid potentials fixed at initial zero/I on live states, so same endpoint value.
- precise compact next-pair and retained-state contract proving replacement in real original W preserves emitted raw and separate submitted challenge on genuine prior passing prefixes. Recursors/other private uses may still fail; no automatic archived Code extraction/equivalence for arbitrary terms asserted.

On actual Q, replacing scan by endpoint value eliminates all its expensive private reads—even if original source computed a vector or matrix on every row of the full rectangular physical record. On hypothetical sign path use q/q+1 selected by sign to compute corresponding endpoint card; no need create any fictitious history or decide which terminal is physically reachable under actual hard seeds. If claimed terminal not graph-reachable, reject that contract or handle ordinary guard/known behavior; total truthful-path coverage must account for such cases. For PH attack family with any actual sign desired, graph terminal reachability can be ensured by literal code containing both terminal branches if physically supported; actual genuine prefixes always reachable. The theorem needs only one feasible truthful hypothetical path with certificates (ROOT2135), so if the endpoint contract has a formal output even for unreachable terminal, define arbitrary value there and ensure relevant truthful path as required. No claim graph reachability alone establishes actual correct sign.

Combine actual source operations that pass this check with existing public exact sign/assignment field adapter R2121 and prefix-relative equality. If every W stage admits such contracts (or other previous allowed cheap/relational projections) and truthful-path coverage under ROOT2135 hidden fingerprint family, and key/compact polynomial cost bounds are met, then PH noncollapse alone excludes universal winning by that theorem, even though original W scans entire actual high-rate histories. The qualifying whole-trace scans no longer charge ANY hard-block observations or dependency tags, because their outputs are known as functions of public e and assumed sign (and explicitly retained charged public inputs). Other genuine expensive block reads remain governed by L2134/ROOT2135 reserve/rank contracts. This is an actual larger source class independent of total private read count; it does not assume every source scan annihilates cycle residuals.

The proof continues to attack original internal unary-degree literal D by actual standard e,u families, preserving original physical clock and separate witnesses. It neither converts internally nonstandard exponents to external fixed standard degree nor reconstructs full original D model. This is a concrete semantic simplification target for proof extraction, not the missing unrestricted proof theorem.

## 6. Verification

Five local Lean declarations (one axiom-free) verify Boolean and integer telescoping, residual equality, noncommutative product telescope, and transition-label certificate propagation without commutativity. Python implements actual historical five-tape table parsing, directed graph live restriction, state-vector potentials, exact residual annihilator diagnostics, and invertible GL₂(F₂) matrix transport discovery.

Twelve actual literal tables, 112,752 explicit table rows, 91,368 live edges, 34 excluded dead states; ten scalar action-label cases discover 320 annihilator combinations and reject 2,240 others, aggregate residual rank sum 30. Example scalar local write0 parity xor requested move0 parity is a nontrivial state potential difference encoded in actual physical action rows; neither parity independently required public. Matrix cases encode labels in actual two ternary work-write action fields, including two noncommuting generators and terminal closing transport; graph solver does not receive hidden construction gauges.

48 genuine G2004/G2012 full marked original Q packets, 304 real native transitions, 110,152 packed packet bits. Source-side control independently parses the actual private trace from monolithic packet, reconstructs all consecutive full rows, obtains actual scanned symbols and table row, checks original step, computes full chronological fold. 1,280 scalar fold comparisons and eight ordered noncommutative matrix comparisons exactly match public endpoint contracts. Original Q checked on actual genuine five-tape executions with valid separate positive assignment / invalid negative challenge, and original degree-four clock, not abstract synthetic Q. These are toy actual native decision codes, not the new hard-evaluator machine; no generic historical Code compiler/ordinary proof AST equivalence, hardness or universal source coverage formalization. No commit/push.
