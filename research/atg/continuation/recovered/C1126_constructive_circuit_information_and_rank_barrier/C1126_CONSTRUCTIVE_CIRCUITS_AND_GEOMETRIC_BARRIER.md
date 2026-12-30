# ATG Cycle 1126 — Constructive circuit information and a global SAT tensor-rank barrier
27 December 2026. Priority: sufficient complexity assumptions for conventional P versus NP independence from PV₁ or stronger. C1121 PC and C1125 WI are the starting points. The model-independence arguments here are mathematical; the supporting Lean code does not certify an arbitrary-model proof of independence.

## 1. Main theorem: a constructive circuit-description criterion

Let D be the literal two-sided first-terminal SAT total-decision sentence of Paper II, with standard meaning P=NP. Write PC for the C1121 polynomial-cut criterion: fixed c and exponent sequence s_j such that, for every k and M, some m≥M and a single native code of length ≤m^c decide every valid CNF of raw length ≤m^j (and reject malformed inputs) in actual elapsed time ≤m^{s_j}, simultaneously j≤k. The cut contains actual canonical assignments, histories, rank and clock records; under P≠NP, PC gives independence of D in full Buss T₂ augmented by all true universal closures of bounded formulas U_b.

We prove PC is equivalent to the following circuit-information condition CI. Fix a standard deterministic universal machine U and a binary serialization of topologically ordered finite Boolean circuits of fixed fan-in. For a circuit C, write desc(C) for the complete gate description (not its exponential truth table). A correct C_L computes SAT on every raw L-bit input, including rejection of malformed CNF. The outer marker is not scanned by the native machine; it is checked by the outer transcript grammar.

There exist c and r_j such that for every k and every lower bound M there are m≥max(M,2) and a single shared string a of length ≤m^c with:

    ∀ j≤k, ∀ L≤m^j, ∃ correct C_L:
      Kt(desc(C_L) | L,a) ≤ r_j floor(log₂ m).                 (CI)

Here Kt(z|y) is minimum program length plus ceil(log₂(runtime+2)) for U actually emitting z given y. All constants may change between the equivalent conditions. L may range over multiples of 3 only, because all other raw lengths are syntactically invalid and can be rejected by a constant circuit.

### PC ⇒ CI: uniform construction from a variable native code

Take a=(actual native code E, m) in a framed record; it is still polynomial size. For each fixed j and each L≤m^j, use the same program (a finite constant may encode j and s_j) to unroll the literal native decider for horizon T=m^{s_j}, retaining the accepting state at horizon (the machine freezes once terminal). This is an ordinary polynomial algorithm in |E|+L+T. It produces an explicit polynomial-size DAG and a polynomial-length description. Since T and |E| are polynomial in m with fixed exponents at each j, generation time≤m^{t_j}. Program description length is fixed for that j and its constant is absorbed into r_j log m for arbitrarily large m. This is CI.

We implemented a concrete native-to-circuit compiler in Python, based on the checked actual flat table format in pinned PaperI.lean. The state has q+2 one-hot flags; input head L+2 flags; each of the five work heads T+1 flags; each work cell one-hot three trits. At each layer:
- compute the 4 input-symbol flags (left boundary, zero, one, right boundary) and the 5×3 scanned-work-symbol flags;
- for each of the 972q legal scan rows, AND the state and measured symbol flags; OR the selected rows into each destination and action value;
- update all five tapes and heads using the selected action fields and clipped moves; freeze if terminal;
- output exactly the YES flag q; the separate NO and live flags are available as controls.

The upper right tape-boundary clipping in the implementation is irrelevant on reachable rows: head≤t<T before a step, so it cannot overflow T. Invalid table words use the usable header or dummy q=1 and freeze rejecting, matching the traceMachine convention. Formula input validation is part of the actual SAT decider being simulated. Gate references are strictly backward. The compiler uses polynomial gate count in q,L,T (a coarse bound 50,000(T+1)(q+L+T+1) suffices: each layer uses constant gate cost per row and per cell/head coordinate), including fixed-size selectors. It serializes gate count/input count self-delimitingly with binary wire fields, and parser rejects malformed or out-of-range records. The circuit may have no output on timeout; correctness on the designated prefix comes from PC's actual terminal-time guarantee, not the circuit compiler. This is not an object-PV verification of the compiler.

### CI ⇒ WI ⇒ PC: verification rather than deciding circuit correctness

Choose an input F of n≤m^j. Self-reduction by adding at most n unit constraints involves queries G of length ≤n+3n(n+4), since raw variable names are unary. Choose the single exact target L, a multiple of 3, above that bound plus 66. It lies below m^{2j+C₀} for fixed C₀, after harmlessly increasing the lower bound on m. Ask CI at scale 2j+C₀ (for target k ask it through 2k+C₀). The correct circuit description program for this L has the logarithmic Kt budget. Run it, parse the circuit, then throughout self-reduction pad every query exactly to L using the C1125 taut-clause construction and evaluate this one circuit. This produces a valid satisfying assignment for every satisfiable F. The length L is deterministic from n and the finite program can compute it (or encode it in O(log m) bits). Its extra computation time is at most a fixed polynomial of the circuit description size, L and n. Thus the existence of the circuit program supplies a witness program with logarithmic Kt cost; WI follows with the same a and adjusted r'_j. C1125 proved WI⇒PC.

Alternatively eliminate uncertainty constructively: enumerate every program in the logarithmic cost budget, run each to its bounded timeout, parse any well-formed candidate circuit, use that candidate for a whole sequence of exact-L self-reduction queries, and check the resulting assignment against F. A candidate circuit need not be known correct; no test of its complete truth table is performed. At least the good candidate returns a valid assignment on SAT, and nothing can make UNSAT return a valid assignment. The finite enumeration, each circuit evaluation, and self-reduction together take polynomial time in m with a fixed exponent at each scale. This is a standard verified portfolio, not a claimed efficient method for certifying whether an arbitrary circuit decides SAT.

### Sparse anchor variant

It suffices to require only a single predetermined exact length H_j(m)=3(m^j+22) (or some length in [m^j+66,m^{r_j}] supplied in the program output) with a correct circuit and the same logarithmic information bound. At scale t=2j+C₀ choose that anchor, which contains all padded search queries on lengths ≤m^j. Conversely PC gives the needed circuit at all anchors by taking a slightly larger index. Thus the full profile, one reconstructible circuit per suitable scale, WI, and PC are equivalent as existence conditions. This is stronger than just comparing a fixed pair of programs; it makes the geometric/network information target explicit.

## 2. The sharp global uniformity distinction

With no shared string a, the **global** condition

    for every sufficiently large exact L divisible by 3,
    some correct C_L has Kt(desc(C_L)|L)≤O(log L)

is equivalent to P=NP. P=NP gives a uniform polynomial circuit generator by clocked unrolling. Conversely for F of arbitrary n, choose L just above the polynomial bound on self-reduction queries; enumerate polynomially many short programs with polynomial timeout, evaluate their candidate circuits in the verified portfolio, and solve SAT in polynomial time. Finitely many small exceptions can be handled separately. This conclusion is about logarithmic *time-bounded* description complexity, even where the best program differs with L. Neither a known generator nor unrestricted plain K of the description is enough.

Indeed, if NP⊆P/poly, a fixed (possibly exponentially slow or worse) program given L can exhaustively enumerate all polynomial-size circuits and all 2^L SAT inputs, using brute-force truth, and output the lexicographically first correct circuit. Plain conditional K(desc(C_L)|L)=O(1) holds under this premise, yet no polynomial-time synthesis follows. Without a circuit-size restriction, the same plain-K fact even follows unconditionally by outputting a huge truth-table circuit. The generation **time** in Kt is crucial. Under P≠NP the global logarithmic Kt condition must fail at infinitely many exact lengths for every proposed constant. It may still hold at the localized scales of CI.

This is also the limitation on deriving independence from merely NP⊆P/poly. A small circuit at each length is not a guarantee of a short, fast description given a common bounded descriptor across all the scales. We have not shown that any new established complexity-class relation beyond the earlier robust-window assumptions implies CI. The new characterization clarifies which constructive uniformity condition is required and how to verify candidates without knowing which is correct.

## 3. A substantial ATG obstruction: global SAT truth tensor has near-exponential flattening rank

The natural raw SAT decision truth table on L bits may be viewed as an order-L Boolean tensor over any field, assigning 0 or 1 to each input string. It is tempting to seek a polynomial CP rank representation of that tensor or a low-bond-dimension tensor train (TT) in natural raw order. This cannot work, irrespective of whether P=NP. We obtained an explicit strong flattening lower bound using only unit/exclusion grammar, not a circuit lower bound.

### Warm-up: equality

Encode an n-bit word by n unit clauses requiring variable i to equal its ith bit. Each half has the same raw length O(n²). Concatenating two halves is satisfiable exactly when their n-bit words agree. The midpoint flattening contains an identity submatrix of dimension 2^n. Thus even this restriction gives rank ≥2^{Ω(√L)} along explicit lengths. Equality itself has a simple linear-size Boolean circuit, so this rank notion does not measure general circuit hardness.

### Stronger construction: non-disjointness

Fix v≥1, N=2^v. Use the N assignments z∈{0,1}^v in lexicographic order. Encode any mask u∈{0,1}^N by a CNF F_u containing one clause for each z. The basic clause is

    E_z = OR_{i=1}^v (x_i differs from z_i).

This clause is false exactly at z. Append one more literal on x₁. If u_z=0, duplicate the existing x₁ polarity; the clause remains E_z. If u_z=1, use the opposite x₁ polarity; the clause is a tautology. Crucially the code length is unchanged and the only variable bit in this final literal is its sign token. As a result F_u accepts exactly the assignments whose mask bit is 1. Concatenating F_u F_w gives a legal CNF that is satisfiable iff there is a z with u_z=w_z=1. Each half is the same length, and all masks have distinct raw encodings, since one controlled sign coordinate per clause recovers each bit.

Exact clause token count is v(v+1)/2+2v+5: begin/end two tokens, v exclusion literals (i+2 tokens each), extra x₁ literal (3 tokens). Thus the concatenated raw length is

    L_v = 6 N [v(v+1)/2+2v+5] = Θ(N (log N)^2).

Let H be the corresponding 2^N by 2^N submatrix of the midpoint flattening of the complete SAT truth tensor. H_{u,w}=1 iff u and w have nonempty support intersection.

Define the disjointness matrix B=J-H. Permute columns by complementation of w; then B is the incidence matrix with entry 1 iff supp(u)⊆supp(w'). Order subsets by size (arbitrary fixed tie breaks). The matrix is upper triangular with diagonal 1. Thus B is invertible over **every field**, including characteristic 2. Since J is rank one, rank(H)≥rank(B)-1=2^N-1. Its row for the all-zero mask is zero, so rank(H)=2^N-1 exactly. Selecting a submatrix cannot increase rank; consequently

    rank(midpoint flattening of SAT truth tensor at L_v) ≥ 2^{N}-1
         = 2^{Ω(L_v/(log L_v)^2)}.

The marker can be held fixed, leaving this rank bound unchanged (or use the raw function directly).

### Consequences and limits

* CP rank of the full raw SAT tensor is at least this large on the L_v sequence (each rank-one tensor becomes a rank-one matrix on every flattening). The corresponding algebraic border-rank lower bound follows as well from the closed determinantal flattening rank obstruction over fields admitting the usual algebraic border-rank definition.
* Any TT in the original contiguous raw bit order must have at least this bond dimension at the midpoint. This does **not** bound every possible permutation-dependent TT ordering.
* More generally any tensor network representing the raw SAT truth tensor must have product of bond dimensions across **any** edge cut separating the two physical halves at least 2^N-1 (expand by all assignments on cut edges, each term is a product of a left and a right tensor). Hence sum of logarithmic bond dimensions across such a cut is ≥log₂(2^N-1), i.e. Ω(L_v/log² L_v). If all bond dimensions ≤L_v^C, a separating cut must have Ω(L_v/log³ L_v) edges. This is a precise topology/representation obstruction.
* The restricted mask function is still simply OR of N pairwise ANDs, a circuit of size O(N). This is **not a P≠NP lower bound or independence result**, only a strong obstruction to using low global flattening/CP rank as a proxy for general SAT tractability. Arbitrary circuit networks can cross the partition many times and need not have small global rank. It tells us not to pursue naive global low-rank SAT encodings as a path to CI; local, compositional or input-dependent reconstructible networks remain possible.
* Conversely low rank alone also fails to imply constructive succinctness: over F₂ all nonzero vectors u of length N give distinct rank-one matrices u·1ᵀ. There are 2^N−1 such matrices. With fixed context and at most q-bit programs there are <2^{q+1} possible outputs, so some rank-one matrices have plain K (and hence Kt) at least N−O(1), even before considering runtime. This is just a counting example, not a claim about SAT circuit descriptions.

There is a useful relationship between the two results: if a geometric network description at each scale can be reconstructed from the common a with logarithmic Kt cost and **evaluated in polynomial time in its explicit size and input length**, it supplies the candidate solver for the verified portfolio. Equivalently one may convert such a polynomial evaluation algorithm to a Boolean circuit. Low rank, by itself, is neither necessary nor sufficient for that constructive route. An efficient description includes both the network wiring and constructively accessible factors.

## 4. Audit and literature

Lean 4.26.0: 30 new checked supporting theorems, imported C1125 and C1121 modules. Includes explicit finite gate-record parsing, checking gate-output range, proof a sound verified circuit portfolio returns no false YES and returns a witness with one good exact-length circuit, unit-clause equality restriction, exclusion toggle theorem, enumeration completeness/count, exact mask satisfiability and matching lengths, polynomial raw length bound. Standard foundations only; no sorryAx. The field rank argument above and the full CI↔PC model transfer are ordinary mathematical arguments, not entire kernel-checked proof. The concrete five-tape literal circuit generator is tested independently rather than asserted Lean verified. It preserves every intermediate configuration on tested words, including terminal freeze, input boundaries, tape reads/writes and malformed code handling, and has a separately checked binary serialization. Python controls: 150 native trajectory circuits, 1575 exhaustive input/terminal checks, 9575 exact chronological configurations (max 774 gates for cases tested); 5460 equality entries, 276 exact mask grammar/valuation checks, 276 exact controlled sign-coordinate checks, 65808 non-disjointness entries, 255 distinct rank-one matrices. The latter finite ranks agree with the exact formula (v=1,2,3; ND ranks 3,15,255). Control counts are not rank proofs.

Prior art: Santhanam & Williams, *On Medium-Uniformity and Circuit Lower Bounds*, CCC 2013, https://people.csail.mit.edu/rrw/WeakUniformityCCC.pdf discusses algorithmic circuit generation and advice. Allender, *When Worlds Collide: Derandomization, Lower Bounds, and Kolmogorov Complexity*, https://people.cs.rutgers.edu/~allender/papers/fsttcs01.pdf and Fortnow's *Kolmogorov Complexity and Computational Complexity* https://lance.fortnow.com/papers/files/quaderni.pdf discuss optimal Kt search. The classical self-reduction, uniform circuit compilation, Levin enumeration, equality/disjointness matrix rank, and flattening lower-bound technique are not novel by themselves. See also *Boolean Circuits, Tensor Ranks, and Communication Complexity*, https://doi.org/10.1137/S0097539794264809 for prior general connections. The candidate contributions are the exact multiscale constructive description equivalence for the conventional bounded-arithmetic independence cut, and the explicit raw grammar's near-exponential full SAT flattening restriction with sign-only coordinates. Do not claim broad novelty without review; these are mathematical refinements and a concrete negative pathway, not a new solution of a recognized open lower bound.

## Reproduction

Lean 4.26.0, release SHA256 873c252b1c6b1392e5720ad8d5a137aabbe72c9f96a930fdb5a1dd1ddc5da454.
    lean -o RobustWindow1121.olean RobustWindow1121.lean
    LEAN_PATH=. lean -o SparseLengths1125.olean SparseLengths1125.lean
    LEAN_PATH=. lean CircuitInformation1126.lean
    python native_circuit1126.py
    python check_geometric1126.py
No public repository changes.
