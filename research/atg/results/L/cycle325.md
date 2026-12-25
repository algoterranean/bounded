# L325 · The exceptional-gate budget of a positive trace witness

Cycle 325. Dependencies [E316](../E/cycle316.md), [L22](cycle22.md), [PI-36](../../proofs/graded-traces.md), [Z297](../Z/cycle297.md), [Z315](../Z/cycle315.md). This is a **necessary condition on witness circuits**, not unprovability in the full parity or threshold theories. It handles Boolean outputs of arbitrary gates, not just parity. Native marked v1; actual one-step clock; ordinary fixed exponents.

## 1. Cutting exceptional gates and selecting a real certified witness

Call an ordinary nonuniform witness family for bare L⁺ a circuit family which takes the complete marked native table E, with input budget m, and gives a marked pair Y and explicit bounded-matrix complete trace Z witnessing

    Good(Y) ∧ Trace(E,Y,Z,Q(n)) ∧ ¬Succ(E,Y,Z).

Output words have polynomial length bounds in m, with the usual marked/padded encoding; L22 supplies a fixed-depth polynomial-size verification circuit for the entire supplied bounded matrix. In particular the verifier does **not** compute a run from scratch. A finite list of candidate functions can be used instead, with the requirement of at least one actually passing candidate on each standard valid E.

Suppose a proposed extractor has a polynomial-size fixed-depth circuit after a designated set of exceptional gates is cut, i.e. replace the exceptional gates' outgoing bits by fresh input bits. The ordinary remaining gates are unbounded AND/OR/NOT and arbitrary gates of subpower fan-in, as in E316. Each exceptional gate may otherwise be arbitrary, including an unbounded parity, unbounded threshold, or arbitrary function of its incoming wires. The circuit is acyclic before cutting. Let b(m) bound the number of exceptional outgoing **distinct Boolean values** across a candidate computation. Fan-out copies of a Boolean wire are not separately charged. For a finite list, one can take the maximum of the exceptional budgets and enumerate each candidate separately.

For every input E at budget m, enumerate in parallel all 2^{b(m)} Boolean valuations to these new input bits, and compute the remaining circuit under each valuation. This is a nonuniform circuit construction; it uses no efficient enumeration of the truth tables of the exceptional gates. The actual exceptional outputs on E occur among the valuations, and on that valuation the remaining gates have exactly their original outputs. Therefore at least one enumerated candidate is a **genuine** complete failing pair and trace. Other valuations need not be self-consistent at the cut or correspond to any computation by the original extractor. This does not matter: check the supplied L⁺ matrix on them and discard those which fail. Select the first valid candidate using only constant-depth AND/OR, NOT and coordinatewise multiplexing. For a finite list, use the same operation on the union of its enumerated candidates. The resulting function has actual L⁺ witnesses on all valid E, depth bounded independently of m and size at most

    (2^{b(m)} · poly(m))²,

where the square is a harmless worst-case estimate for the parallel checks and least-index selection, and the ordinary subpower arbitrary-gate fan-in bound is not increased by this construction. The verification works even when the two outputs from a guessed circuit fail to encode canonical markers or consistent traces (reject them by the same matrix). It also handles variability of actual output lengths, which cannot be ignored in a direct projected-endpoint argument.

When b(m)=O(log(m+2)), this gives an E316-class witness function and is impossible. The reduction to the L22 short-trie/long-PMM family composes the actual table serializer and endpoint projection (both ordinary AC⁰), and then E316b supplies the contradiction. Thus no fixed finite list of candidate functions with such a cut budget can witness L⁺. The statement holds on the hard family alone, not merely with a success requirement on every table.

## 2. The enlarged quantitative circuit lower bound

The E316 restriction proof extends to a regime of superpolynomial size, provided the number of layers is fixed and the exceptional gate replacements leave arbitrary-gate fan-in at a fixed stretched-log scale. Specifically:

**Lemma.** Fix 0<α<1 and D≥1. There is an ε=ε(α,D)>0 such that PMM on the full layered permutation promise of E316 with width N and k=floor((log₂ N)/2) cannot have depth at most D, size at most exp(O((log N)^{1+ε})), with unbounded AND/OR/NOT and arbitrary gates of fan-in at most exp(O((log N)^α)), along any unbounded sequence of N. In particular it cannot have size exp((log N)^{1+o(1)}) at any fixed depth.

The constants in the O's are fixed for the circuit family. Size includes gates/wires; truth-table complexity of an arbitrary gate is uncharged. Because edge variables and full endpoint outputs are present, this is the full permutation promise, not a different partial-matching or monotone formula model.

Proof. Repeat fixed-endpoint circuits for every source/target by relabeling the first and last layers, increasing size by at most a factor polynomial in N and not increasing depth. As in E316, write N_i for the residual width before layer i and r_i for the common upper bound on the height of the vertex-query trees of all gates resolved so far. Put N_0=N, r_0=1 and set

    ℓ_i=floor(N_i^{1/(4(r_i+1))}),
    s_i=ceil(8(log(S+2)+log N)/log N_i),
    r_{i+1}=4r_i²s_i, N_{i+1}=ℓ_i,

where S is the enlarged all-pairs size bound. These are not constants at fixed N, but the simultaneous BIP counting lemma E316a holds uniformly for positive integer parameters satisfying its stated numerical conditions. Let L=log N. Define integers a_0=0, A_i=sum_{j<i} a_j, a_{i+1}=2a_i+A_i+1. Choose ε sufficiently small that

    (1+A_D+a_D) ε < 1−α.

We verify inductively r_i=O(L^{a_i ε}) and log N_i=Ω(L^{1−A_i ε}). The assertions hold at i=0. The floor in ℓ_i changes its log by o(1) once the quotient log N_i/(4(r_i+1)) tends to infinity; this happens by the stipulated strict inequality. Thus log N_{i+1}=Ω(L^{1−A_{i+1} ε}). Also log(S+2)+log N=O(L^{1+ε}), so s_i=O(L^{(1+A_i) ε}); multiplication of r_i²s_i gives the claimed exponent a_{i+1}. All hidden constants can depend on D and the original size constants, and not N. The s_i≤N_i/3 and 4r_i²s_i²k<ℓ_i hypotheses hold for large N, since r_i,s_i,k are powers of L while ℓ_i grows as exp(Ω(L^{positive constant})).

For an arbitrary small gate, the simultaneous restriction lemma with J≤exp(O(L^α)) gives failure probability at most

    [ C J r_i (2k)^{r_i} ℓ_i^{r_i+1}/N_i ]^{s_i}.

By construction ℓ_i^{r_i+1}≤N_i^{1/4}. Also log J=O(L^α)=o(log N_i), and log r_i+r_i log(2k)=O(L^{a_i ε} log L)=o(log N_i). The last two follow respectively from α<1−A_i ε and (a_i+A_i) ε<1. Hence for sufficiently large N the bracket is ≤N_i^{−1/2}. For ordinary OR use the single union DNF; AND via complements, NOT by reversing answers; these cases need J=1. The chosen s_i makes the total failure probability over even S gates strictly less than one:

    S · N_i^{−s_i/2} ≤ S · exp(−4(log(S+2)+log N)) <1.

Choose a common restriction at this level making all gate trees have height ≤r_{i+1}; heights of earlier trees do not increase. Continue through D levels. Final r_D=O(L^{a_D ε})=o(L), while k grows linearly in L, and log N_D=Ω(L^{1−A_D ε}) tends to infinity. Thus select a live source-target pair on the remaining full permutation promise and apply E316's unqueried-matching adversary: a correct query tree of height r_D<k cannot distinguish connecting from nonconnecting completion. Contradiction.

No quantitative ε uniform in D, α→1, or arbitrary varying subpower fan-in is claimed. In particular the hypothesis K(N)=N^{o(1)} alone does not imply the margin log K=o(log N_i) when log N_i has fallen below a fixed positive fraction of log N. This is why the logarithmic exceptional-gate version in §1 uses the original E316 theorem with polynomial size, and the present superlog version states a fixed α margin.

## 3. Witness corollary at a fixed stretched-log scale

Suppose the circuit family in §1, after cutting, has arbitrary gates of fan-in at most exp(O((log m)^α)) for a fixed α<1, bounded depth, and polynomial size before enumeration. If b(m)≤(log m)^{1+o(1)}, the enumeration and checked selection yield circuits of size exp((log m)^{1+o(1)}), with the same arbitrary-gate fan-in and bounded depth. Composing the L22 table serializer and endpoint projection changes m to poly(N), so all hypotheses of §2 hold. Apply the lemma at the hard family with k=floor(log₂ N/2); its exact native short-trie layout and inclusive time bound are already verified in E316c. Contradiction.

More quantitatively, for the fixed ordinary depth after composing verifier, selection, serializer, and projection there is an ε>0 for which b(m)=O((log m)^{1+ε}) is impossible, with fixed hidden constants. This ε is small and depth/α dependent. It is **not** a uniform numerical bound for all possible proof depths. In contraposition, in any extraction regime satisfying the above gate assumptions, no fixed finite list whose exceptional-bit budgets are eventually bounded by log^{1+o(1)} m witnesses actual L⁺. Formally a certificate-generating circuit must escape this bound on the hard family, not necessarily on every table width or every arbitrary input. The logarithmic version of §1 has no fixed-α restriction.

For a V⁰(2) or VTC⁰ extension whose term-hull witnessing construction names appropriate parity/threshold circuits, this gives a test of **proposed proof extractions**: it is insufficient to add a logarithmic or, at fixed stretched-log α, slightly superlogarithmic bottleneck of unbounded parity/threshold information to otherwise E316-class witness computation. The gates may be nested before cutting; no top-layer placement assumption is needed. Even mixed arbitrary exceptional gates are covered. For TV⁰/PV₁ an extractor might have ordinary depth growing with input size; this argument only applies if cutting leaves bounded depth and the other bounds stated.

This does not identify a new genuine extension of V⁰ with unrestricted parity axioms. The restricted circuit family with a small number of exceptional gates is not in general closed under bounded comprehension: taking polynomially many copies of such a function can create polynomially many exceptional outputs. The customary term-hull absoluteness argument would require proving such closure, so it cannot be imported here. Similarly a proof in V⁰(2)+Bα is not known to have the above low exceptional count; ordinary witnessing allows polynomially many arbitrary parity gates. Consequently this is a conditional obstruction on proof witnesses, **not** an extension of E316 nonproof to those whole theories. In particular no conclusion for TV⁰, PV₁, negative L⁻ or NoRef₂.

The proof uses the simultaneous BIP lemma and actual checked witness structure, not an unsupported ACC⁰ or TC⁰ lower bound. It gives a quantitative reason an isolated parity or threshold enhancement cannot solve this particular trace-selection problem, while identifying the required next step: obtain a restriction on the exceptional-information budget from a proof-theoretic hypothesis, or a different circuit lower bound beyond that bottleneck.
