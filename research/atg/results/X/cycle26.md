# X26 · Cofinal failures of eventual capped negative search

X, revision 2. Independent adversarial audit of PI-28. The argument passes under the local-stage convention and recomputation below. This is an analytical extension of [X25](cycle25.md), using the machine, exact trace encoding and theory of [L22](../L/cycle22.md). In particular, the implementation qualifications in X25 still apply.

## Statement

There is a model of T₀ with a sequence of valid tables c₁,c₂,… whose actual bit lengths mᵢ are cofinal in its number sort, such that for each standard i and each standard rational 0<β<2 the model satisfies

    ∀Y [Good(Y) ∧ n(Y)≤⌊mᵢ^β⌋ → ∃Z Succ(cᵢ,Y,Z)].

Here n counts serialized formula bits and m excludes the logical length marker. The successful canonical tableau through the inclusive deadline (n+2)² can be given the fixed polynomial ceiling in L22. The sequence is external. In particular T₀, hence V⁰, cannot prove even

    ∃B ∀E [valid(E) ∧ m(E)>B →
             ∃Y (Good(Y) ∧ n(Y)≤⌊m(E)^β⌋ ∧ ∀Z ¬Succ(E,Y,Z))].

A falsifier would be a proof of this sentence at such an exponent in the specified theory. There is no standard truth assumption here. This gives neither two-sided independence nor an uncapped nonproof. It does not address FP terms.

## Compactness obligations

Use the elementary diagram of L22's enriched standard structure, with fresh constants cᵢ and unary string functions Gᵢ. Require valid codes, m₁ greater than each standard integer, and mᵢ₊₁>(mᵢ+2)^(i+1). For each ground string term t in this language including nested G symbols and each standard rational 0<β<2 require

    Good(t) ∧ n(t)≤⌊mᵢ^β⌋ → Succ(cᵢ,t,Gᵢ(t)).

Also impose |Gᵢ(t)|≤P(mᵢ+|t|+2) with one fixed standard polynomial P bounding all canonical replies and the default. One can require the length bounds universally. No induction or comprehension scheme is enlarged by the G symbols. Fixed integer powers express each cap comparison.

Given a finite fragment, take all indices through its largest subscript, choose a common rational β*<2 at least as large as each required cap, and use that same cutoff for every occurrence. Choose qᵢ=q^{bᵢ} states, q tending to infinity through powers of two, with fixed positive integers bᵢ and bᵢ₊₁>(i+1)bᵢ. The exact bit lengths mᵢ=Θ(qᵢ log qᵢ) then satisfy the gaps eventually. Any chosen size is polynomial in any other, with exponents depending on the finite fragment.

List G occurrences after their dependencies, including the calls in the consequents. This produces J chronological attempts

    Yₛ=Aₛ(E₁,…,Eℓ,Z₁,…,Zₛ₋₁),     answer required from E_{i(s)}.

Treat calls in other positions of terms the same way. Terms with no calls need only their ordinary interpretation. All non-G functions have polynomial bounds and nonuniform AC⁰ circuits with unary number sizes, so all Aₛ have fixed depth and polynomial size measured at **any** of the qᵢ. Standard parameters have fixed lengths. Arbitrary relations in L22 remain excluded from term operations. The objective is to return, at each attempt, a canonical genuine successful trace if eligible through β* and a fixed default otherwise. For a fixed code index equal queried words must have equal replies, including queries used only as subterms. The common cap and final deterministic execution will ensure this.

## Why the one-table bound needs a change

The X25 proof that monitors every earlier prescription can have monitored length Ω(√Nⱼ) at a stage assigned to i, with Nⱼ=⌊mⱼ^β*⌋ and j much larger than i. This may exceed even the total state count of table i. Polynomial comparability allows such quantities as **circuit sizes**, while the **output count** in the restriction and sensitivity bounds must depend only on i. The remedy is to recompute the earlier completion on the changed inputs and preserve a single bit certifying the validity of the recomputed history.

Use [X25's parameters and native construction](cycle25.md) separately at each size. Each table contains only the local subsequence of its own stages, in chronological order. Unused tables can be fixed valid rejectors. Set

    σ=1−β*/2,     0<a<min(β*/2,σ/10),      0<δ<a/20,
    Hᵢ=⌊qᵢ^a⌋,   Wᵢ=largest power of two ≤qᵢ^(1−2a),   kᵢ=⌊log* Wᵢ⌋,
    pᵢ=qᵢ^(−δ),  gᵢ=⌈qᵢ^(2δ)⌉,   D=⌈2/a⌉.

The local trie, short permutation slots and long shifted parity boards use o(qᵢ) states. The deadline check at n>Hᵢ is O_J(n√n gᵢ polylog(qᵢ))=o(n²) since 2δ<a/2. Earlier acceptances terminate without accessing any later records. The short arm and compensated verification are as in [X24](cycle24.md) and [L24](../L/cycle24.md). The logical original data xₛ of each stage comprise its own independent fair raw bits and independent uniform permutation chains with independent fair payloads. Its pᵢ-star mask is external and independent. Other stages' masks are invisible to the computation of the original tables.

## Induction with recomputation

After processing stages before s, fix their original data and masks as constants. The completion Qₛ₋₁ maps the remaining original data (xₛ,…,x_J) to a full tuple of physical tables. Maintain these properties.

1. Qₛ₋₁ is AC⁰ of polynomial size, leaves unprocessed stages identical, and does not depend on any unprocessed masks.
2. For every residual input, including otherwise unsuccessful inputs, the processed chains have fixed matrices and each processed parity group differs from its fixed raw base by at most one bit.
3. Under the original independent sampling of all stages and masks, with probability 1−o(1), every earlier eligible attempt succeeds on this completion by its own local stage. This probability is unconditional.

The initial completion is just serialization. Define a total truncated dialogue on Qₛ₋₁. For every r<s, send its Aᵣ query, test eligibility, and return the canonical successful trace if eligible and accepted by its own local stage. Otherwise use default. Compute Vₛ₋₁ as the conjunction that every eligible query so far has such a success. If true, every returned reply agrees with the intended actual reply by induction from the start of the dialogue. If false, the definition still gives a total circuit.

All these computations are AC⁰ in the residual originals after earlier originals and masks are fixed. The relevant transitions visit only earlier local stages. Earlier chain paths are constant. An earlier parity prefix is its constant base parity toggled by an OR indicating a changed bit in the prefix, valid even off the intended history by property 2. Header choices, arithmetic and padded time slices are handled by the enumerations in X25. The truncated evaluator has no need to follow a current or future unknown permutation endpoint or compute parity of an unrestricted current group. The number of earlier calls and the circuit depth are fixed for this finite fragment.

Put i=i(s), let fₛ be the target for Aₛ on this truncated dialogue, and define

    Bₛ(xₛ,…,x_J) = (Vₛ₋₁, fₛ).

The target includes activation and scale, a full short record and the [aligned-index record](cycle24.md) at each long scale, with inactive records set to zero. Its length is O_J(Hᵢ+√Nᵢ polylog(qᵢ))=qᵢ^(1−σ+o(1)). A preserved active target answers any eligible query producing that target. In particular the query and even its formula can change. An ineligible or trie query requires no installed answer. The validity bit and local target are the only outputs of Bₛ.

### Raw step

Fix all data except the current raw bits and mask. Apply the [AC⁰ criticality bound, Theorem 1](https://williamhoza.com/teaching/autumn2024-circuit-complexity/switching-lemma.pdf#page=1) to the bits of Bₛ. The circuit is independent of the mask. With probability 1−o(1) every restricted bit has decision depth at most a fixed T large relative to 1/δ, and each raw group has a star. The two error bounds are |Bₛ|(pᵢ polylog(qᵢ))^T and O_J(qᵢ log(qᵢ) exp(−pᵢ gᵢ)). Choose T stage by stage since only prior encoders occur in Bₛ. Testing all star fillings of weight ≤2T and single-bit neighbors detects all relevant stars on this event by the two-path argument in X25. At most 2^T|Bₛ| groups are spoiled.

In each scale bank of ⌊qᵢ^(1−3a)⌋ raw bits a chunk of D boards of Lₜ groups each has at most Lₜ qᵢ^(−a) spoils. Otherwise the scale alone has order at least qᵢ^(1−4a−2δ) spoils, too many. Independent cyclic shifts miss a clean group at any position with probability ≤Lₜ qᵢ^(−aD)=o(1) after summing over positions. Enumerate all headers and choose the first covering each position with a clean group containing a star. Flip one such star if necessary for that target bit. The positions have disjoint groups, and a fallback flips nothing. The sparse prescription and desired short and header payloads, denoted Dₛ, are AC⁰ in the current permutation data and future originals when the current original raw and mask are fixed. They have O_J(√Nᵢ polylog(qᵢ)) bits. All fallbacks preserve property 2.

Write xₛ′ for the resulting raw-edited data. On the good restriction, Bₛ(xₛ′,…) equals Bₛ(xₛ,…), since only irrelevant stars changed. The left side uses **Qₛ₋₁ on the new residual input**. Earlier physical outputs can differ.

### Permutation step

Use a fixed order for current short and header slots. Overwrite their endpoints with the desired bits in the single pre-edit Dₛ. To analyze slot u, fix every other original, including the current raw base, its mask and all other current permutation slots. For the one remaining variable slot monitor

    (Dₛ, Bₛ(xₛ′ with all current slots before u overwritten using Dₛ, …)).

This circuit is AC⁰ in that slot. In the second component one reruns Qₛ₋₁ on the partially edited residual originals. Only preceding current endpoints need to be hardwired. The endpoint of slot u is never computed in the monitor.

List coordinates of the original payload of u whose flip changes the monitor. If the actual edit changes the recomputed Bₛ then its endpoint is listed. Indeed, if the virtual flip changes Dₛ, membership already holds. Otherwise the current raw changes and all preceding current overwrites used in the monitor are identical, so the virtual flip has exactly the actual effect in the second component. Earlier tables' processed records can change in either evaluation.

The [X14 sensitivity and permutation relabeling argument](cycle14.md) applies since the monitor length is at most O_J(√Nᵢ gᵢ polylog(qᵢ)), with polynomial AC⁰ size measured at Wᵢ. In particular expected list length has the same bound up to polylogarithms, and hit probability is at most that bound times polylogarithms divided by Wᵢ. A larger hit rate would amplify after independent relabeling to contradict [Rossman's full permutation bound following Theorem 1.6](https://eccc.weizmann.ac.il/report/2024/107/download/#page=6). The exponent loss from the Hᵢ+O_J(log² qᵢ) slots gives total error at most

    qᵢ^(−σ+3a+2δ+o(1))=o(1).

There was no conditioning on a valid past, the raw restriction event or any prior slot's successful edit.

### Closing the induction

Let xₛ* be the complete local installation. Fix original xₛ and its mask and set Qₛ(future)=Qₛ₋₁(xₛ*(future),future). Once these originals are fixed, current matrix endpoints and base group parities are constants, and installation is AC⁰ in the future originals. Properties 1 and 2 follow. By the unconditional union bound the old validity bit is true and the raw and permutation steps preserve Bₛ with probability 1−o(1). The old valid history is then genuine on the new completion, even if some of its traces changed. The preserved target is answered by the current installation or earlier verified acceptance. This gives property 3 through stage s.

At the end all J eligible attempts succeed on one actual tuple of tables. Repeated eligible calls at the same table return the same padded trace, because success by the earlier cutoff is genuine success of the complete deterministic execution. Repeated ineligible calls have the same default. Thus each Gᵢ extends to a total function, using the default elsewhere. This proves finite satisfiability.

## Cofinality and scope of the transfer

By [first-order compactness](https://math.berkeley.edu/~scanlon/225af13lectures/ModelTheoryNotes.pdf#page=79), take a common extension and its ground-term substructure closed under the Gᵢ and all old symbols. Then take the old-language reduct. The [L22 least-witness argument](../L/cycle22.md) gives bounded-number absoluteness and inheritance of T₀. It applies to any tuple in the hull, regardless of whether its generating terms used G symbols. Each eligible Y is some ground t, and its specific successful tableau Gᵢ(t) belongs to the same hull. This defeats the negative tail inside the hull.

Every number in the hull has a finite generating term. Take I to be at least one and at least every index of a constant or **G subscript** occurring in that term. By induction on the term its magnitude, or a string's length, is at most a standard polynomial in mᵢ+2 at i=I. Use the old functions' true polynomial bounds in the elementary extension and the imposed bounds for G. The increasing gap exponents ensure that some later mⱼ exceeds this polynomial. Hence no internal B witnesses eventuality.

A variant prescribes qᵢ=q₁^i for all standard positive i in place of the growing adjacent gaps. The state count is a named shallow header function. Every finite fragment still has polynomial comparability and arbitrarily large q₁. A term bounded by a polynomial in mᵢ+2 at a fixed I is bounded by a standard power of q₁, hence exceeded by some prescribed mⱼ. This is an alternative cofinal family, with no internally quantified sequence assertion.

The proof uses strict σ>0 and a fixed finite number of advances in each compactness test. It gives no uniform estimate for a growing number of attempts. In particular, replacing all standard β<2 by a single internal exponent approaching 2, or passing to β=2, requires further work. The next section extends the external collection of caps.

## X26b · Joint superpolylogarithmic losses

The [R26 construction](../R/cycle26.md) passes independent review. Combined with recomputation it gives the following stronger simultaneous assertion. In the same type of T₀ model, at every cᵢ, the successful-response assertion holds for **all standard unary cap functions** C with 0≤C(m)≤m² satisfying

    C(m)(log m)^d / m² → 0    for each fixed d>0.

Unary functions of m with these bounds have nonuniform AC⁰ names by tabulation, as number arguments count in unary. In particular a bounded-number formula defining such a cap in the standard structure works in the pure language, by elementarity followed by bounded-number absoluteness. For functions not definable in that language the simultaneous assertion uses the named symbols. The quantifier over cap functions is external, without variable internal parameters. An uncountable schema is allowed by ordinary first-order compactness.

In each finite diagram fragment use the same horizon N(m)=⌊m²/B(m)⌋ for every call at length m. Take the maximum of 1 and the finitely many requested caps as C*(m). At sufficiently large m choose

    B(m)=min(B₀(m), ⌊m²/C*(m)⌋),

where B₀ is the explicit R26 loss or X26c below. Then N≥C* and B=m^o(1) grows faster than every fixed power of log m. Values at small sizes can be set to one. This use of a single cutoff avoids any inconsistency of defaults between calls to the same Gᵢ. The argument does not require a computable way to find the onset of the asymptotics.

Here are the checks needed to extend R26 to **arbitrary** such B. At a current size q put w=log₂ q, λ=log₂ B(m(q)). Thus log w=o(λ) and λ=o(w). Let a=1/100, δ=1/10000, H=⌊B^a⌋, W of order q/B^(2a), M₀ of order q/B^(3a), G of order B^(2δ), p=B^(−δ), D=⌈3w/(aλ)⌉, T=⌈20w/(δλ)⌉, using the R26 dyadic rounding. The local target fₛ with its validity bit has at most q B^(−1/2+o(1)) bits since √N=O(qw/√B). All fixed polynomial factors in w are B^o(1).

* The R26 public list uses Pₜ the least power of two at least D Lₜ+1. For each pattern with at most Lₜ B^(−a) spoils, one independent tuple misses some position with probability at most Lₜ q⁻³<1/2. The probability that some such pattern is missed by every entry is strictly below 2^(D Lₜ−Pₜ)<1. Fix a covering list independently of all originals and masks. The list lookup and shift storage use O_J(D²w∑Lₜ)=o(q) states. A single header contains O(w) bits. At each n only the active header per stage needs enumeration. The D partial parity indicators have a polynomial-size truth table because 2^D=q^o(1), even where 2^D is much larger than B. No truth table is used on unrestricted G-bit data. The address strip uses poly(w) cells and the long deadline ratio is B^(2δ−a/2+o(1)). The short cutoff exceeds every fixed power of w eventually. The [R25](../R/cycle25.md) short scan, full duration of a failed draft and frozen successful tableau still apply.
* The R26 use of 2^T=B^o(1) to sum support sizes would fail in general. Let dᵤ be minimum decision depth of a restricted monitored bit u. The [criticality bound](https://williamhoza.com/teaching/autumn2024-circuit-complexity/switching-lemma.pdf#page=1) gives Pr[dᵤ≥j]≤η^j for j≥1 with η=p poly(w)=o(1), uniformly over the fixed independent conditioning data. Hence

      E[2^{dᵤ}] = 1+∑_{j≥1} 2^(j−1) Pr[dᵤ≥j] ≤ 1+η/(1−2η).

  The number of relevant stars of u is at most 2^{dᵤ}−1. Sum the looser 2^{dᵤ} bound and use Markov with factor B^(1/10). Except with probability at most B^(−1/10), the total support size is ≤q B^(−2/5+o(1)). No independence across outputs is needed. This is smaller than the spoil threshold of order M₀ B^(−a)/(DG)=q B^(−4a−2δ−o(1)) per scale.
* Retain T for detection only. The probability some depth exceeds T is ≤q B^(−1/2+o(1)) η^T=o(1). Conditional on a good restriction and fixed other inputs, each relevant variable is seen by a fair probe with probability ≥2^(−2T), by fixing all other variables on two distinguishing paths. R26's q³ independent fillings and their one-star neighbors therefore miss any relevant bit with probability at most poly(q) exp(−q³·2^(−2T))=o(1), since 2^(2T)=q^o(1). These probes are independent external data of their own stage, invisible to previous maps until fixed. Groups without any star have total probability O_J(qw exp(−pG))=o(1). The encoder defaults obey the one-flip bound on every residual input. Its AC⁰ circuit uses the public list and probes, without any gate computing a minimum decision depth.
* Use the recomputed monitor (Dₛ,Bₛ on partial edits) of X26 above. Its length, even including selected raw chunks, is bounded by q B^(−1/2+2δ+o(1)). This need only be smaller than W by every fixed polylogarithmic factor. To see the quantitative point, let R≥1 bound expected list size including sensitivity losses, with R/W smaller than every inverse power of w. If hit probability exceeded w⁵R/W, take ⌈W/(w²R)⌉ independent relabeled tests in each inner OR of [X14](cycle14.md). True miss is ≤exp(−w³), false hit ≤O(w⁻²). AND over W² independent copies and then OR over W² such independent ANDs gives error ≤O(W² 2^(−W²)) on each promised input, beating the union bound over (W!)^k as k=⌊log* W⌋. All circuits remain polynomial in W by finite-fragment comparability. Fixing coins contradicts the full permutation lower bound. Thus one may sum over O_J(H+w²) slots at cost B^(−1/2+3a+2δ+o(1))=o(1).

All probability estimates refer to the law of original data. In particular no common successful restriction for every possible future realization is claimed. The Q induction and hull argument carry over, including all standard rational β<2 in the same model. This is a simultaneous extension to standard losses. It does not settle a fixed polylogarithmic loss or the full square.

## X26c · An explicit pure cap with loss (log m)^{Θ(log* m)}

The common-multiple certificate of R26 is sound. For moduli 1+ic,1+jc a common divisor divides j−i and then c, hence is one. The product lower bound uses y>0. The construction with r growing as log log m, prescribed squaring residues and c=b·r! has product logarithm O(r(log b+r log(r+1)))=o(log m) at the proposed lower endpoint. The maximal r tends to infinity, so b^r≤m gives b=m^o(1).

Here is a smaller explicit loss using the same device and X26b. The logarithms in the asymptotic description occur only in the external proof. Define B₀(m) as the greatest b≤m admitting the certificate below, or 1 if none. Quantify r,g,h,c,y,x₁,x₂,x₃≤m with

    2≤r≤g,   1≤h≤r,   c≥max(b,g),   y≥1,
    i divides c and 1+ic divides y for all 1≤i≤g.

For 1≤i≤g let Aᵢ,Uᵢ,Fᵢ denote the remainders of x₁,x₂,x₃ respectively modulo 1+ic. Require

    A₁=2,   Aᵢ₊₁=2Aᵢ for 1≤i<r,   Aᵣ=g,
    U₁=1,   1≤Uᵢ≤r for 1≤i≤h,
    Uᵢ₊₁=A_{Uᵢ} for 1≤i<h,   A_{U_h}>r,
    F₁=g,   Fᵢ₊₁=g Fᵢ for 1≤i<h,   F_h=b.

All remainders use bounded quotient and residue witnesses, including nested access by Uᵢ. This is one fixed bounded-number formula with no string witness. The cap condition is n b≤m² using the defined b.

For any certificate g=2^r, the U entries follow the tower starting at one up to its last value ≤r, and b=g^h. In particular h=Θ(log* r) as r grows, where log* measures iterations of log₂ to reach at most one. Pairwise coprimality gives m≥y≥b^g. Thus r≤log₂ log₂ m, and log₂ b=r h=O(log log m log* m). Conversely let r=⌊(log₂ log₂ m)/3⌋ for large m and take these exact g,h,b. Set c=b·g! and y=∏_{i=1}^g(1+ic). Then c≥max(b,g), each required residue is at most c and below its modulus, and

    log₂ y=O(g² log g + g log b)=o(log m).

Take x₁,x₂,x₃ independently below y by the Chinese remainder theorem with the required residues, zero elsewhere. This fits the bounds. Since log* r=Θ(log* m) at this choice of r, it gives log₂ b=Ω(log log m log* m). Therefore B₀(m)=(log m)^{Θ(log* m)}, which meets the superpolylogarithmic and subpower requirements of X26b. This particular presentation gives a pure V⁰ eventual nonproof at a cap closer to m² than R26's certificate. No optimality is claimed.

## X26d · A uniform family of polylogarithmic losses

The cofinal construction also distinguishes a uniform statement from its individual standard instances. Define a pure bounded-number relation Cert(m,d,b) by existence of g,c,x,y≤m with

    1≤d,   d²≤g,   c≥b,   1≤b≤m,   y≥1,
    i divides c and 1+ic divides y for 1≤i≤g,
    F₁=g²,   Fᵢ₊₁=g² Fᵢ for 1≤i<d,   F_d=b,

where Fᵢ is x modulo 1+ic. Let A(m,d) say such a b exists and B_d(m) be its greatest value, defaulting to 1. The guard d²≤g ensures that excessive d cannot force an arbitrarily severe loss. For each fixed positive standard d,

    B_d(m)=Θ_d((log₂ m)^d),     A(m,d) eventually holds.

**Proof of the estimate.** Put L_g=lcm(1,…,g). Elementary bounds sufficient here are

    2^g/(g+1) ≤ L_g ≤ 2^(4g).

For the lower bound every binomial coefficient in row g divides L_g. Its exponent at a prime p is a sum over pʲ≤g of differences of floors, each at most one by counting p-powers in factorials. Thus the prime exponent is at most that in L_g. Use the maximum coefficient and the row sum. For the upper bound L_{2k}/L_k divides the central binomial coefficient in row 2k. For each prime at most one of its powers lies in (k,2k], and if present its term in the factorial difference is one. Iterate the estimate L_{2k}≤2^(2k)L_k through powers of two and bound a general g by the next power of two.

By coprimality, m≥y≥c^g≥L_g^g, so g≤C√w for w=log₂ m and an absolute C at large m. The recurrence gives b=g^{2d}. Conversely choose g=⌊√w/4⌋ and c=g^{2d} L_g. For 1≤d≤w^(1/4)/3 one has d²≤g eventually and log₂ c≤4g+2d log₂ g=4g+o(g) uniformly. Set y=∏_{i=1}^g (1+ic). Then log₂ y≤g(1+log₂ g+log₂ c)≤(4+o(1))g²<w. Choose x below y with the required residues, each at most b≤c. This proves A(m,d) and, uniformly in that range, (c₀ w)^d≤B_d(m)≤(C²w)^d for some absolute c₀>0. In particular the displayed fixed-d estimate follows. The certificate is pure bounded-number arithmetic even though the external estimate uses logarithms.

**Uniform nonproof.** In ordinary V⁰ and T₀ one cannot prove the single assertion

    ∀d≥1 ∃B ∀E [valid(E) ∧ m(E)>B ∧ A(m(E),d) →
        ∃Y (Good(Y) ∧ n(Y) B_d(m(E))≤m(E)² ∧ ∀Z ¬Succ(E,Y,Z))].

The guard A may also be dropped. In the enriched language one can additionally use the exact named loss cap ⌊m²/(1+⌊log₂ m⌋)^d⌋ for m≥1, an ordinary nonuniform unary number lookup, with output at most m².

Add one positive number constant d* to the diagram, bounded by m₁ and exceeding all standard integers. Require A(mᵢ,d*) and successful traces for every eligible ground attempt at the indicated cap at each cᵢ. In each finite fragment take

    d* = ⌊(log₂ m₁)^(1/8)⌋.

All the finitely many log₂ mᵢ are comparable to log₂ m₁ up to fixed positive factors. Thus d* lies in the uniform estimate range for each i, the guard holds, and both the certificate loss and exact named loss are superpolylogarithmic and mᵢ^o(1). Apply X26b with the common maximum of requested horizons at each size. For these finitely many tables one may use these losses directly as functions of the common construction parameter. Only their asymptotic bounds and the local hardwired cutoffs enter the proof. The additional number d* is fixed independently of every sampled table and increases no polynomial budget. Its bound by m₁ keeps the cofinality argument valid. In the hull every candidate threshold B for this one d* is exceeded by some mᵢ with a genuine certificate and a successful trace for every eligible query. This disproves the uniform assertion in that model.

The exponent witnessing the failure is nonstandard. This argument leaves **every individual fixed standard polylogarithmic loss open**. No standard truth or two-sided independence conclusion follows.
