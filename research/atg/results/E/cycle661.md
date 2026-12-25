# E661 — Ordinary full-clock search beyond PV: a conditional PH upper-bound theorem and precise short-response resources

Restored from original E661 analysis after cloud reset. This cycle uses no new clock hierarchy. Target exactly PI218 ordinary capped search Ψ and where specified R630 ordinary binary-exponent early-success sentence. New result: ordinary search conditional independence throughout finite bounded arithmetic and its unions under P≠NP plus a relatively mild explicit subexponential deterministic SAT upper bound. Separates proof-sensitive cost gap from exotic-clock cofinality issue. No unconditional higher-level ordinary result or fixed quadratic L₂ nonproof.

## 1. Time class stable under finite actual transcript computation

Let D be deterministic time bounded for some fixed positive integer C by

    H_C(n)=2^{2^{(log₂ log₂(n+16))^C}}

up to constant, polynomial factors and eventual domination. This is the D656 class (integer ceilings/larger C absorb rounding); it includes quasipolynomial time and considerably larger bounds. Fixed algorithms and fixed C throughout. Useful estimate:

    log₂ H_C(n)=2^{(log₂ log₂(n+16))^C}=n^{o(1)},
    H_C(n)=2^{n^{o(1)}}.

For fixed C,D there is C' such that H_C(H_D(n)+n+O(1))≤H_{C'}(n) eventually: taking two logarithms gives O((log log(n+16))^{CD}) before absorbing constants by raising fixed exponent. Polynomial input resizing, finite sums/products, fixed powers and finite compositions remain in this class. Constructible integer majorants exist: compute ceiling integer loglog index, raise to fixed integer power, output corresponding binary or unary finite clock when required; time to write it within class. No arbitrary unbounded sequence of compositions claimed closed.

For PI218 ordinary unary exponent d, any fixed H_C(d) is eventually strictly below 2^d. All genuine candidate strings, actual simulations, complete trace arrays and capped one-hot chains fit if their cumulative costs stay D in d. This is external measured bound, not an alternative native clock.

## 2. Concrete conditional theorem for every finite T₂^i and S₂^i

**Hypothesis U:** ordinary SAT has some deterministic algorithm in D (in particular quasipolynomial SAT suffices). Separate from P≠NP; not asserted true or implied by P≠NP.

**Lemma.** Under U every fixed PH predicate and every fixed FP^{Σ_i^p} function for each fixed standard i has an ordinary deterministic D implementation.

Proof: start P⊆D. If predicates in a fixed preceding PH level have deterministic D algorithms, a fixed nondeterministic polynomial-time oracle machine for next level answers its polynomially many oracle calls deterministically with those algorithms on polynomial-length queries. Now an ordinary nondeterministic computation with time D; choose fixed explicit constructible integer clock majorant as above. Cook–Levin construction on this fixed clocked nondeterministic machine produces a Boolean formula of length and construction time polynomial in actual clock and input length, both D. Apply hypothesized deterministic SAT solver. Composition closure gives D time for next PH level, and complement simply negates. Induct over fixed finitely many levels. Fixed FP oracle transducer has polynomially many polynomial-size queries; replacing calls yields D runtime with original polynomial output length. External ordinary complexity theorem, not internal collapse proof or uniform solver across all levels. □

**Theorem.** Under U none of exact ordinary saturated search formulas E629 (or exact ordinary early-search forms R630 with corresponding supplied-data checks) is provable in any finite T₂^i or S₂^i or their increasing unions, in appropriate fixed one-sorted language. Under additional ordinary P≠NP they are independent there.

Proof for PI218 Ψ^b: suppose fixed T₂^i proof. Buss actual KPT witnessing theorem (source E637) applies to exact FP open-equivalent supplied matrix or conservative Σ^b_1 checking graph in ordinary language. Obtain fixed finite h_j∈FP^{Σ_i^p}, fixed k, universally true extracted sequential disjunction. Choose ordinary deterministic D implementations by lemma. Use actual native self-code C(s,s,D) and exact PI218 proof-directed program for unary d=|D|: compute candidates; raw match emits genuine supplied assignment and accepts before own reply; otherwise recursively simulate exact E_d on candidate, supplying actual elapsed-τ positive trace and ordinary capped chain with cap τ (truncate to saturated t if necessary at small d). Non-Good dummy. Canonical earlier-stage termination is PI218 finite induction; duplicate raw formulas accept with earlier valid assignment. External input never supplies checking witness.

Let B₀(d) polynomial setup/code bound and B_{j−1} bound prior canonical costs, candidate/reply lengths, native acceptance times. Input length of next h_j polynomial in d+B_{j−1}; ordinary runtime/output length bounded by D function of quantity. Earlier callback, actual native simulation, code construction, compare, append, trace serialization fixed polynomial overhead in actual costs/lengths, with at most fixed k stages. Saturated chain at M=τ_j has d+1 rows width τ_j+1, actual generation/size polynomial in d+τ_j+|Y_j|. Hence cumulative stage costs bounded by

    B_j(d)=Q(d+B_{j−1}(d)+H_C(Q(d+B_{j−1}(d)+1))+1)

for fixed polynomial Q and fixed C enlarged to cover algorithms. Finite composition in D, B_k≤H_{C*}(d) eventually fixed C*. Actual native interpreter overhead included, no unit-cost oracle hidden. Each Good candidate accepts by τ_j≤B_k(d). Choose ordinary d such that B_k(d)<2^d≤(n_j+2)^d even n_j=0. Saturation cap τ_j leaves t=τ_j; actual positive trace falsifies its matrix. Non-Good candidates falsify theirs. Entire genuine standard KPT disjunction false, contradiction. U alone for positive nonproof; standard truth and negation nonproof require P≠NP.

Same finite cost proof applies directly R630 actual early matrix with ordinary unary exponent, supplied elapsed reply, no cap chain. For ordinary binary exponent choose actual numeric d represented by binary bits; input/code smaller than polynomial(d), bound in d still valid. Pure binary exponent-string supplied chain length polynomial in bit count and elapsed τ also within bound. E629 saturated positive/supplied-existential negative imply guarded by proved local implications; their proof T₂^i gives guarded proof contradiction. Precise literal binary universally parameterized variants imply flat by same substitution/local length-witness lemmas, hence nonproof (binary existential ones have separate growth caveat). No arbitrary unbounded conservation.

S₂^i⊆T₂^i, finite proof in increasing union lies in fixed finite level. Standard truth iff P≠NP established for exact ordinary statements; standard soundness gives conditional independence. Genuine ordinary polynomial exponent, not reindexing requiring unprovable cofinality. Weaker than desired P≠NP-only higher-level result because U additional. No claim PA or arbitrary alternative SAT encoding. □

## 3. Proof-specific oracle footprint: actual normalization requirement

U can weaken to condition on particular KPT list from proposed proof. Without U, each fixed PH predicate has deterministic exhaustive-oracle time 2^{q^b} on query length q, fixed b≥1 (E637). Original FP oracle transducer polynomial in complete actual supplied-data length S, counting oracle calls. If on actual canonical inputs every query length bounded by

    q≤2^{(log₂ log₂(S+16))^c}

fixed c, exhaustive evaluation D as function S: q^b≤2^{b(loglog S)^c}; overhead absorbed by bigger fixed exponent. Familiar q≤(log(S+16))^c gives quasipolynomial time. Same finite actual dialogue §2 excludes hypothetical proof admitting such list, no global SAT upper bound.

Second sufficient local condition in terms of chosen ordinary degree d: all actual oracle queries across canonical earlier steps satisfy q≤d^δ, fixed δ>0 with bδ<1 (b covers finitely many oracle algorithms). Each call ≤2^{O(d^{bδ})}. Nonoracle work/call count polynomial in actual full transcript. Fixed finite stage recurrence polynomial overhead in previous transcript and exp(d^{bδ}), yields B_k(d)≤2^{O(d^{bδ})}poly(d) with fixed constants <2^d. Must hold for actual self-code/canonical reply inputs at arbitrarily sufficiently large d, not ordinary unrelated short inputs. No syntactic bound on all possible replies required.

Concrete proof-theoretic sufficient statement for P≠NP-only higher independence: every actual putative proof admits witnessing normalization with deterministic term implementations having D runtime along genuine canonical transcript path (or preceding query-size witness bounds). Not automatic from KPT; general query length polynomial in S may be much larger. Condition concerns existence of suitable extraction/implementations, not all syntactic witness descriptions. Useless long oracle queries can be added to a term without changing result; term equality doesn't prevent this. No such proof normalization derived.

Compression resource clarified: deterministic early trace described by table, raw input and elapsed time, but exact supplied matrix requires genuine full chronological record (actual cap chain in Ψ). Compressed replay recipe not itself valid trace. Reconstructing full bytes once polynomial in its length, affordable under D. Replacing actual response by compressed short name is not licensed. Difficult feedback: unrestricted h_{j+1} may build PH query polynomial in *full* prior trace length, introducing fresh exponential in that length rather than its logarithm. First exhaustive evaluation on poly(d) input may cost exp(poly(d)); next oracle calls introduce further exponentials. Earlier tower argument works precisely because ordinary d-clock inequality need not hold. Storing compressed description in machine memory doesn't shorten logical input to h_{j+1} or oracle query. Genuine proof-dependent compression must address this exact interface.

Universal black-box theorem transforming all FP^NP terms on actual supplied-data arguments into deterministic D terms would imply SAT∈D: take term ignoring earlier replies, reading arbitrary ordinary binary word carried by exponent representative bits (or unrestricted raw parameter field), returning SAT oracle bit. First term no trace compression to exploit. Over all relevant tuples/arbitrary representatives such claim solves ordinary deterministic upper-bound problem. Does not rule out normalization for very special proofs of original lower-bound statement or construction using selected unary representative D=1^d. It explains generic syntactic oracle compression isn't routine.

## 4. Binary ordinary-exponent finite-proof test

R630 early binary formula quantifies ordinary numeric d, fixed FP comparator on its bits and actual elapsed tally; no d+1 cap chain required. Set d=2^ℓ (numeric; canonical binary length ℓ+1), actual binary parameter in self-code. |e| polynomial ℓ, not d.

If hypothetical finite-level proof admits **one-round** KPT list, its lone PH-function evaluation (ordinary exhaustive simulation) ≤2^{poly(ℓ)}, as is native simulation/output. Current Good matches before own reply, elapsed τ obeys bound. Choose ℓ so large τ<2^{2^ℓ}=2^d≤(n+2)^d. Genuine early trace falsifies sole disjunct, or non-Good already falsifies it. No such one-round extraction possible unconditionally. Proof-shape obstruction, not general nonproof.

Stronger proof-shape version: arbitrary fixed k but at most one unrestricted PH exponential evaluation, every other h_j D runtime on actual supplied lengths (or §3 footprint). Before unrestricted stage finite canonical costs in binary length ℓ are H_C(ℓ). At stage input polynomial in H_C, its ordinary runtime ≤2^{H_{C'}(ℓ)} fixed C' (powers absorbed). Subsequent D computations preserve latter bound up to increasing C': loglog(2^{H_C(ℓ)}+16)=log H_C(ℓ)+O(1)≤2^{O((loglog(ℓ+16))^C)}. Raising fixed power and two exponentiations yields ≤2^{H_{C''}(ℓ)}; polynomial overhead/fixed stage sums preserve. Since H_{C''}(ℓ)=2^{ℓ^{o(1)}}=o(2^ℓ), cumulative actual τ<2^{2^ℓ}=2^d eventually. Genuine early reply diagonal excludes proof shape too. Only one unrestricted PH evaluation, not arbitrary many. Binary ordinary exponent affords slack while each d still specifies standard polynomial.

For full binary rectangular CapPow, one-round result also works (actual d-row certificate generated only final reply, after sole acceptance). Do not transfer multi-round single-expensive-stage result to full rectangular syntax: earlier reply may already contain d+1 rows length ≥d, destroying ℓ-based advantage before unrestricted evaluation. Benefit specific to early comparator without full-d cap chain. R630 does not establish reverse unary→binary early implication absent representability proof. Direct obstruction for binary formula itself and stated proof shape.

## 5. Relation to adaptive E653 and endpoint

E653 adaptive System-T dialogue bounded teacher replays earlier queries and actual traces from state. Gives genuine termination and restricted PR bounds, but PR bound in d need not fit 2^d. Finite PH KPT above gives stronger finite-composition property when actual term runtime obeys D (globally U or local footprint), retaining ordinary clock after genuine simulation/reply cost. Adaptive state threading itself no quantitative upper bound on number/cost of requests. No way found to force short-query property on all proofs without U or altering exact response syntax.

Gain actual ordinary full search conditional independence throughout bounded arithmetic under P≠NP+deterministic SAT∈D, plus checkable proof-specific condition sufficient to remove U. No fixed L₂, unconditional ordinary higher nonproof, exotic clock or generic rank theorem. Further improvement should directly target genuine transcript query lengths/dynamic execution budgets, not lossy reply substitution.
