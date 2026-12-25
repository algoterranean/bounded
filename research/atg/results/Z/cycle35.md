# Z35 · Transporting a logarithmic execution suffix in VL

Z, revision 1. Independent proof for PI-39, submitted to PI and L under the [contract](../../baseline/Track_A/WORK_ORDERS.md). It uses the [L22](../L/cycle22.md) v1 conventions and [PI-35](../../proofs/boundary.md). This is internal to the specified two-sorted theory. No separation hypothesis enters the equivalence.

## Statement

For each fixed pair of pure bounded-number graphs N(m), s(m), provably functional, total, nonnegative and polynomially bounded in VL, assume VL proves for some fixed standard constants A,C≥0

    ∀m  s(m) ≤ A + C · floor(log₂(m+2)).

Then **VL proves the pointwise equivalence** of the following two formulas, hence also of their universal closures L⁻ and Q(N,s), and of the versions with the same eventual threshold on m.

    ∃Y [Good(Y) ∧ ∀Z ¬Succ(E,Y,Z)]

    ∃Y,P [Good(Y) ∧ (n≤N(m) ∨ Trace(E,Y,P,t)) ∧ ∀Z ¬Succ(E,Y,Z)]
    t = min((n+2)², N(m)+2+s(m)).

Here E is arbitrary, m is the unmarked program length with L22's invalid default, n is the formula length and the graph values are evaluated outside the disjunction. Y has no upper bound. A model of VL and an E satisfying only one side for any such graphs would refute the claim. The logarithmic bound is on the extra time s. The entire requested prefix may be much longer.

### Which version of VL

Use [Nguyen, §3.6, Definition 3.33](https://www.cs.toronto.edu/~pnguyen/studies/thesis.pdf#page=59), V⁰ plus SinglePATH. For an a-vertex graph of out-degree exactly one on 0,…,a−1, the required conclusion is a coded sequence P starting at 0 and following an edge from (P)_i to (P)_{i+1} for every i<a. Use the legal-graph implication displayed there. The stray “P ↔” preceding the cases in the draft is not a well-typed formula. The number projection is [Definition 2.20](https://www.cs.toronto.edu/~pnguyen/studies/thesis.pdf#page=31), the first marked entry or the length default, eliminable by bounded formulas. Our adjacency string has no edges outside the declared range. Thus the path equations themselves force every used vertex into range. We never need a guarantee on a nonfunctional graph. Conversely the usual exactly-one premise with a sequence of vertices implies the malformed-input version by returning the empty string off the premise. One can re-encode a given sequence by one mark in each row with indices through a, columns below a, using bounded comprehension. These indices fit the bound ⟨a,a⟩ of the displayed definition. We take a≥2 and use only a proper initial part of the path. No independent reachability predicate, aggregate recursion or nonuniform function is used.

### A pure logarithm and internal place values

The number sort of V⁰ extends IΔ₀. Use the bounded graph D(i,v) of v=2^i with the provable binary exponent laws, [Krajíček, Basic bounded arithmetic, p. 66](https://www2.karlin.mff.cuni.cz/~krajicek/kniha.pdf#page=82) and [Cook–Nguyen, §3.3.3, Exercise 3.53(a–f) and the following capped function](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=68). In particular D(0,1), D(i,v) implies D(i+1,2v), outputs and exponents are unique where defined, and D(i,v),D(j,w) imply D(i+j,vw). These are bounded graph laws. Totality of unrestricted exponentiation is unnecessary.

For M=m+2 take the bounded maximum L of i≤M admitting v≤M with D(i,v). Equivalently take the first i whose positive power v≤M satisfies 2v>M. To see existence, if no such crossing occurs, bounded induction through M supplies at each i a power i+1≤v≤M by doubling, impossible at i=M. For a positive power above 1 its half is a power at the preceding exponent by the binary power and successor laws. Descending through any given witness therefore supplies all earlier powers, strictly increasing, by bounded induction. This proves both the maximum description and uniqueness, and gives the actual floor logarithm. For the alternative BIT convention of [PI-36](../../proofs/graded-traces.md), the digit at L is one since v≤M<2v and all higher digits vanish, so its positive bit length is L+1 for this BIT definition.

Fix d≤33+s(m) and h=2d+1. We have h≤67+2A+2CL. There is a power

    4^h ≤ 4^(67+2A) M^(4C).

Indeed D(L,v) for v≤M gives D(4CL,v^(4C)) by a fixed number of products. Multiply by the fixed power 4^(67+2A) and descend to exponent 2h. Every exponent used is therefore backed by an actual bounded witness. Bounded comprehension can present all p_j=4^j for 0≤j≤h, with p₀=1, p_{j+1}=4p_j. There is no auxiliary powers-of-two assumption in the sentence. In particular s(m)=floor(log₂(m+2)) itself works, including m=0, and so do fixed multiples or an added fixed constant. A purely standard asymptotic estimate on an arbitrary graph would not by itself establish the internal hypothesis.

## Proof

The mixed formula implies the negative one by dropping P. For the converse fix a good negative witness with formula length n. If n≤N, use empty P. Otherwise put ℓ=0 for N<30 and take the greatest multiple of three at most N−30 in the other cases.

**Recover the common prefix.** As in PI-35, preserve the first ℓ formula bits. An empty or closed prefix needs no repair. In an open clause ending in a sign complete it with a stroke and literal end. A partial stroke run needs only a literal end. Add a literal on variable 1 agreeing with the original assignment and close the open clause. The original good nonempty formula names a variable. All retained closed clauses are satisfied, the completed partial name does not exceed its original index, and the new literal suffices for the open clause. Truncate the assignment to the new maximum. At most 18 bits are added and the resulting good pair has length of formula between ℓ and N. If it has no successful trace, choose it for the short branch.

Otherwise take a successful full trace of that pair. The static certificate concerns the same E. Copy through time k=ℓ+1 on the original long formula. Before transition j≤k the input head is at most j−1≤ℓ. A move onto position ℓ+1 does not inspect that position until the next transition. The short deadline reaches k and the long requested time t is at least k. Repack with long input range and target work/output capacities, zero or blank on untouched cells. The row at k is the base configuration R. It includes a complete copy of each tape through t by blank extension and all emitted bits. Head and output-length bounds follow by bounded induction on the supplied trace. The remaining duration is

    d=t−k ≤ N+1+s(m)−ℓ ≤ 33+s(m).

This includes N<30 and clipping at T. If d=0 the prefix already suffices. Any invalid E is covered by the short negative case because no trace on it can succeed.

**Record only changes.** Treat R and the long input as fixed string parameters. Let c₁,c₂ be the initial work positions in R and o its output length. A suffix vertex stores

    (i, state, input position, work positions x₁,x₂, appended length r, U₁,U₂,V).

Here i≤d, each x_j≤t, 0≤r≤d, state≤q+1, input position≤n+1, and U₁,U₂,V are numbers below p_h. For tape j and cell x within distance d of c_j, digit index l satisfies l+c_j=d+x, hence 0≤l<h. In U_j digit zero means read the old symbol from R. Digits 1,2,3 mean an explicit write of blank, zero, one respectively. Thus erasure of a nonblank is distinguishable from leaving it unchanged. Outside this interval use R unchanged. The first o output bits are also read from R. Digits 0,…,r−1 of V encode appended bits 0,1 by their own values. All later bits of the available output space are zero. Initially i=r=U₁=U₂=V=0, with all other fields copied from R.

For w<p_h and l<h the digit e is defined by the unique bounded decomposition

    w = b p_{l+1} + e p_l + v,     e<4,    v<p_l.

For positive divisors use the greatest quotient with product at most the dividend, then the unique remainder. Replacing e by any e′<4 produces a number below p_h with the other digits unchanged. Indeed the higher quotient and lower remainder are unchanged, and p_i divides p_j whenever i≤j by their bounded recurrence. Thus this is a bounded-number operation. No string needs to be converted into a number by an unbounded sum.

**Graph.** Encode the fixed tuple by adding one to a mixed-radix index using the displayed field bounds plus one as needed. Reserve vertex 0. Choose graph size a greater than the product of the fixed number of radices plus d+2, so a>d+1. Bounded division decodes the fields. A single edge from 0 leads to the initial tuple. Unused indices, final tuples i=d, and off-invariant tuples can self-loop. To be explicit, at i<d require |x_j−c_j|≤i, x_j≤k+i, r≤i, o+r≤k+i, and legal appended digits below r. All tuple fields must be in range. A halted state increments i alone, preserving all other fields.

For a running state read the long input or its correct sentinel and the two decoded work symbols. Select the unique row of E using the supplied static certificate. Update both local digits at the old head positions, apply all moves with the native wall conventions, and update the state. On an append set digit r of V to the new bit and increment r, even if this step halts. Increment i. Before a live step i<d both addressed cells lie in the windows, and r<d<h. A head can move at most one cell, output length increases by at most one and k+i<t. Thus the new fields fit and satisfy the tests at i+1. The edge predicate consists solely of bounded-number tests with fixed string parameters. Comprehend exactly these ordered pairs, with no bits outside the domain. The initial tuple exists without any packing of R, each checked transition is functional, and the fallback makes the graph total on all other vertices.

**Extraction.** Apply SinglePATH once. At path index i+1, for 0≤i≤d, bounded induction shows the vertex carries elapsed time i and satisfies the invariant. It starts with the tuple from R. The update preserves all fields outside the writes, moves and optional append by the digit identity. Thus the decoded configuration agrees with R at time k and satisfies each local execution test from time k through t, including the frozen branch. One bounded comprehension fills the target tableau, using the copied static fields and prefix through k, then the decoded rows at k+i. Include full one-hot fields, symbols, appended output and padding. None of these inductions quantifies over a growing sequence of string witnesses. Keep the original long negative witness and its universal exclusion of every full successful trace. This proves the pointwise converse.

## Scope and accounting

The graph size is at most a fixed polynomial in m+n+2, since q≤m on the valid branch, t≤(n+2)² and each of three numeric change records is bounded by 4^(67+2A)(m+2)^(4C). Adjacency and path arrays have polynomially bounded paired offsets. The construction uses one supplied short success when it exists and no choice of successful output. The added graph computation is a logical construction outside the native clock. No additional table, advice, preprocessing for the native program, selector or aggregate cost is assumed.

In particular a positive proof of either presentation in VL would give the other, as would a proof of either negation. Under P ≠ NP the genuine v1 executions and SAT reduction give standard truth and the standard model of VL excludes proofs of the negations. No positive proof or nonproof in VL follows here. [PI-34](../../proofs/boundary.md) gives a nonproof for the divergent logarithmic surplus on its stated near-quadratic thresholds in V⁰ and T₀. The path axiom supplies extra information, so this argument does not move that nonproof to VL or yield a V⁰ proof of the equivalence. The following reduction identifies exactly how much of the path axiom suffices.

## Independent audit of X35b · The converse over V⁰

I pass the proposed converse for **pointwise** transport with zero cutoff. Write r(v)=BitLength(v+2) using the provable exponent convention above. For a fixed positive integer C, let Path_C say that each out-degree-one graph on a≥1 vertices has a sequence from 0 following its edges through C r(a) transitions. Use bounded row coordinates, or code a sequence with one mark per row. Then the following extensions are equivalent on their common language.

    V⁰ + [∀E (L⁻_E → Q(0,r)_E)]
    V⁰ + Path_1
    V⁰ + {Path_C : C≥1 a fixed standard integer}.

Here the subscript E means the matrix at E before universal closure. The first claim uses a single implication at every E. An implication between the two closed universal sentences would not allow its application to a specially chosen program known individually to satisfy L⁻_E. A model satisfying one extension but violating another would falsify the comparison.

**Upper direction.** In the proof above increase the number a of graph vertices to at least (m+2)^(A+C+36), using self-loops on all extra vertices. For L=floor(log₂(m+2))≥1 this gives r(a)≥(A+C+36)L+1≥d+1 by the same fixed-product power laws. Thus Path_1 already gives the full part of the path used in extraction. In particular take N=0 and s(m)=r(m)=L+1. This upper direction applies also to other N and s whose hypotheses are available in the weaker extension. For the ordinary logarithmic surplus no added guard is required.

**Lower direction.** Fix C and a graph with vertex count a≥1 and exactly one outgoing edge at each vertex. Put

    M=a+2,   r=r(a),   h=r+C+2,   D=8(C+3),   q=M^D.

All these are numbers of the base theory, r≥2 and 2^(r−1)≤M<2^r. Take w=BitLength(q+1), meaning the ordinary bit length of q+1 without another shift. Rows 0 through q+1 of width w are obtained by bounded comprehension of their quotient/remainder digits. To check increment at position j, the carry occurs precisely when the remainder modulo 2^j is 2^j−1. This is equivalent to every lower digit being one by induction on j, splitting the next remainder into its old remainder and a multiple of 2^j. No step through q+1 overflows, and q+1 has leading digit one. The needed powers are at most 2(q+1). Therefore the static certificate exists already in V⁰ for this presentation. This also supplies the width needed to write all big-endian destinations. Every later trace uses that same certificate by [L28b](../L/cycle28.md).

Use state 0 for entry, trie states indexed by 1≤u<2^(h+1), h emission slots per such node, and a disjoint state for each graph vertex. Unused states reject. This fits q. Indeed 2^(h+1)≤2^(C+4) M≤M^(C+5), and h+1≤M^(C+4). Contiguous offsets use only these bounds, yielding a table of raw length m=q+1+36q(w+12). All work scans copy the symbols and keep the work heads still. Complete all 36 rows per state. The input moves right from the left sentinel into node 1. At depth i<h a bit b advances to child 2u+b while moving right. A right sentinel at any depth through h invokes the short answer specified below. At depth h on a data bit, enter the graph state for 0. Each graph state on every scan stays stationary and jumps to its unique successor, without output. This arm cannot accept. Default unused cases reject.

**The short trace exists internally.** For a word F of length n≤h and i≤n, require its prefix node u to satisfy

    2^i ≤ u < 2^(i+1),    BIT(i−1−j,u) ↔ F(j)   for every j<i.

This is bounded, with the powers polynomial in M for fixed C. The empty prefix uses u=1. From u the next prefix has code 2u+F(i) by quotient and remainder. Conversely halving any code recovers the preceding one and the remainder fixes its low bit. Bounded induction therefore proves existence and uniqueness for every prefix, without assuming an array of prefixes. The same argument encodes any correctly sized assignment of length l≤n by an integer with leading marker 2^l. For each trie node decode its word, use the bounded v1 tests with these digits, and choose the least integer carrying a verifying assignment of exactly the required length, if any. A good supplied pair ensures one exists at the corresponding node. Bounded minimization and comprehension define these choices in the table, simultaneously for all nodes. Failure to find an assignment makes that node reject on the right sentinel.

If the selected answer is empty, accept on the right sentinel. Otherwise enter emission slot zero on that sentinel, stay there in input position, emit one prescribed bit per subsequent slot and accept on the final emission. From the prefix predicate the state at 1+i is the code of the first i bits and the input position is 1+i. After the sentinel the slot number and output prefix are fixed by time and the chosen answer. Work remains blank, and the halt and output freeze through T. All fields now have bounded-number tests, so comprehension builds the full tableau. The finish time n+2+l≤2n+2≤T includes n=0 and does not depend on agreement with the supplied answer. Thus no good short pair can satisfy the negative tail.

**Force a graph path.** A conjunction of h+1 ordered tautology blocks with assignment 1 is a good long word. On any putative successful trace the first h+1 data bits lead to graph state 0 and subsequent states stay in the graph by bounded induction. It is impossible to accept. This supplies L⁻_E without constructing the graph path. Apply the assumed implication at this E. The returned Q witness must have n>h by the preceding short-success construction, so its positive prefix is mandatory. Since m≥q≥2^(D(r−1)),

    r(m) ≥ D(r−1)+1 ≥ h+Cr,      T ≥ (h+3)² ≥ h+2+Cr.

The first comparison uses r≥2 and the displayed D, and the second uses h≥C and h≥r. The prefix through min(T,2+r(m)) thus reaches time h+2+Cr. Its state at h+2 is graph vertex 0. Comprehend the graph labels of the next Cr states together with that first one. Bounded induction on this supplied prefix verifies every graph edge. This proves Path_C for every fixed C and completes the equivalence. No comparison of this intermediate theory with all of VL in the reverse direction has been proved here.

**Costs and controls.** The trie is constructed from bounded enumeration of at most 2^(h+1) nodes and at most that many encoded answers per node, both polynomial in a+2 at fixed C. The dummy states and static rows fit the displayed q,w bounds. The machine pays one transition per graph edge. No selected formula is fixed in advance when extracting the path. The proof is analytical. For inherited controls run `python3 -B verify.py --lean` from atg. The expected final line is `PASS all requested controls`. These controls do not mechanically check the logical transfer. The next test is whether the single graph principle survives an implication between the universally closed sentences, where the individual program instance is no longer available.

