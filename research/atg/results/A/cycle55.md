# A55 · Optimal semantic records and robust failure of joint decisions

A with PI, Cycle 55. Audit of the PI extensions of [X53](../X/cycle53.md), [G52](../G/cycle52.md) and [L52](../L/cycle52.md). [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). All estimates are external for the v1 SAT language and ordered Boolean circuits. No SAT complexity assumption. The lower bound concerns records preserving specified information. It does not price arbitrary implementations or native programs.

## A55a · Exact assignment sets cost Θ(n/log n) bits

For each fixed ε>0, n-bit v1 words map to O(n/log n) bits preserving the full set of verifying assignments by fan-in-two circuits of size o(n^(1+ε)) whose wires have fixed-depth AC⁰ reconstructions. For every sufficiently large admissible n every exact assignment-set key, regardless of computation, needs Ω(n/log n) bits in the worst case. The lower bound applies also to precomputed records supporting just satisfiability after freely chosen unit suffixes.

**Upper.** More generally assume f(n)≤n grows faster than every fixed power of log n. Use a dyadic B in [c(log₂ f)²/2,c(log₂ f)²] for small absolute c>0. For signed supports of clauses shorter than B tokens count each sign of each name with weight equal to its index. Repetitions do not matter. The number of candidates is at most

    exp(√B) ∏_{i≥1}(1+exp(−i/√B))² ≤ exp(3√B),

by weighting all admissible sets by at least exp(−√B) and summing the geometric series. Choose c with exp(3√B)≤√f. For each opening compute all sign presences in the short window by bounded interval tests, compare to each candidate by bit equality and take OR across the positions. Include empty clauses and tautologies. With syntax and endpoints as in X53a this costs O(n√f polylog n)=o(nf) gates.

For dyadic j from B to log⁴ n use the first-multiple clause anchors of X53a. In each O(j) window compute the signed support of the retained clause directly. Write a presence flag and sign bits for names below U, the first dyadic ≥√j. For each dyadic u≥U below 2j encode names in [u,2u) separately per sign. At most Q=ceil(2j/u) distinct names occur per sign. Partition the u positions into Q consecutive intervals of width W=ceil(u/Q), with truncated last interval and empty tail intervals as needed. Write 1^t0 for each interval occupancy t, padded at the end to 2Q bits overall, and separately the ascending occupied offsets within each interval in order, width ceil(log₂ W), padded to Q entries. Width zero needs no offset bits. Decoding uses exactly Q delimiters. The length per sign is O(Q(1+log₂ W)). For u=2^i U, Q=O(√j/2^i), W=O(4^i), so summation gives O(√j) bits per window.

Each window costs only polylog n gates even with polynomial overheads in j. Use ordinary binary adder trees on the local presence indicators. Every internal count is a sum on a known subinterval of length polylog n. Count groups of log n bits by truth tables, then sum groups of Θ(log n/log log n) partial counts by truth tables on O(log n) input bits. A fixed number of rounds suffices. Each physical adder wire can be reconstructed by tabulation of its input counts. Partial ORs and endpoint tests have direct shallow descriptions. The position of a delimiter is its ordinal plus cumulative occupancy, and an offset uses its rank among occupied names.

For j>log⁴ n use X53a unchanged. Long slots use

    O(∑_{j≥B} n/√j + ∑_{j>log⁴ n} n log(2j)/√j)
      = O(n/√B+n log log n/log² n) = O(n/log f)

bits over dyadic scales. Including short records, framing and X53a witnesses of O(√n log n) bits gives L=Θ(n/log f) after padding. Total gates are o(nf) including O(n polylog n) long preprocessing. Take f=n^min(ε,1) for the first assertion. On equal valid keys all clause truth conditions and the maximum name agree. All malformed inputs have the same failure key.

**Lower and context variant.** Let N=n/3, t=2⌈log₂ n⌉. A clause using each name 1 to t once has b=2+2t+t(t+1)/2 tokens, independent of signs. For each x in {0,1}^t choose signs making x its unique falsifying assignment. Take k=floor(N/(2b)) distinct such clauses and concatenate in canonical order. Each set S yields exactly the assignments outside S. If testing under suffixes reserve a further u=4t+t(t+1)/2 tokens for the t units fixing a proposed x. Append a common sequence of eight- and eleven-token tautologies on name one to the prefix to reach N−u tokens (or N in the pure assignment-set version). The gap is Ω(N) and every gap ≥77 is realizable by choosing 0 to 7 eleven-token clauses for the residue modulo eight. The units fill the suffix exactly. Padding preserves the maximum name. Distinct S give distinct sets of assignments, and a suffix x in their symmetric difference gives different decisions in the context version. Hence at least binom(2^t,k) keys are needed. Its binary log is at least k(t−log₂ k)=Ω(n/log n), up to an additive one for variable-length strings. A key preserving merely the decision of the complete word escapes this bound.

## A55b · The PI code passes

For fixed prime q the L by M matrix in X53b exists with M=Θ(L), constant positive relative row-code distance and O(L log L) field operations for both the map and its transpose. Take δ=1/1024 and 12 independent random neighbors per left vertex on two sides of size L. Probability some size-s set with s≤δL has fewer than 8s neighbors is at most

    binom(L,s) binom(L,8s) (8s/L)^(12s) ≤ [e^9 8^4(s/L)^3]^s.

The sum is less than one. Of the 12s incidences from such a set at least 4s arrive uniquely by counting excess. Apply sums along edges, counting multiplicity. Every nonzero vector of weight s≤δL grows to at least 4s. Retain the input and ceil(log₂ L)+1 successive layers. Some retained layer has weight ≥δL for each nonzero input, even if subsequent layers vanish.

For each of M=ceil(C L) outputs independently select one random position of each layer and sum the chosen symbols with independent uniform field coefficients. For any fixed nonzero input each output is nonzero with probability ≥δ(1−1/q)≥δ/2 by conditioning on a nonzero in the good layer. Chernoff gives failure probability ≤exp(−δM/16) to achieve distance δM/4. Choose C>16 ln(q)/δ and union over all nonzero inputs. The network uses O(L log L) edges and operations. Reversing the linear graph and summing incoming contributions with the same edge coefficients applies the transpose at the same asymptotic cost. No uniform algorithm for finding wiring is asserted. In X53b all adder wires are constants conditional on enable after freezing raw banks.

## A55c · Even almost half the rows can be exempted

Fix a prime power p^a, f as above and m=m(n)≤n with n/log f=o(m). Use pure bounded-number graphs of the specified gate budget nf and list length m with the intended standard meanings. For each fixed rational 0≤η<1/2 the following assertion is true standardly and independent over the true universal AC⁰[p^a] expansion and its V⁰(p^a) reduct, with any specified standard floor.

> Every pointwise total correct v1 SAT decision circuit at admissible n above the floor, with ≤nf gates, and every represented m-row list of n-bit words admit a single answer string plus a represented list of at most floor(ηm) exceptional row indices such that all other answers are correct.

The negation requires a counterexample list where every candidate and every such exception list have an actual disagreement outside the exceptions. This formulation avoids assuming that the set of disagreement positions exists internally. For f=n^min(ε,1) one can take m of order n log log n/log n. No endpoint m=Θ(n/log n) is asserted.

**Sharper block estimate.** Use q=3 for p≠3 and q=2 otherwise. As in X53c take s independent uniform blocks of U=ceil(n^(1/6)) symbols. The probability of jointly predicting all s sums modulo q by a polynomial-size fixed-depth AC⁰[p^a] family is ≤q^(−s+o(s)) for s polynomially large. Indeed X53c's restriction-of-characters argument bounds half this probability by the fraction of frequencies within sd edits of a word in which zero is weakly modal on every block. Here d=polylog n is the common degree bound of the pointwise vector approximant. Each such frequency is within U^(1/4) edits of weak mode in all but sd/U^(1/4)=o(s) blocks. In one block this event has probability ≤1/q+O(U^(−1/4)) by symmetry and the pair-count estimate of X53b, since any tie or difference within 2U^(1/4) is that rare. Union over exp(o(s)) choices of exceptional blocks proves the estimate.

Group b consecutive sums and encode them injectively in w=ceil(b log₂ q) bits. Use s=b floor(m/w) with b a large fixed integer. Each bit becomes one X53c row, with a constant truth table on b residues appended to the local gates. The O_b(U²) token bound still permits exact padding to n. Remaining rows are fixed. Decoding a candidate costs constant depth. The chance of exactly predicting all m bits is therefore at most

    2^(−m b log₂(q)/w+o(m)).

For each fixed XOR error mask the same bound applies. The Hamming ball through floor(ηm) has size at most 2^(m H₂(η)), by the binomial theorem with parameter η (η=0 directly). Choose b with b log₂(q)/w>H₂(η). Probability of this much agreement is exponentially small in m. The approximation argument holds in the standard finite sample. The desired bitmap is not smuggled into the hull.

**Installation.** In X53b use A55b and K=ceil(log^c n) symbols per block. Choose c after fixing the finite fragment's depth and polynomial size envelope, so nd/M=o(√K) for every required approximant. This order is legitimate because even n f≤n², all fields have fixed polynomial bounds and after freezing banks every active internal adder wire is constant conditional on enable. Changing c does not increase the depth of the external simulation. Both MK and the O(L log L) linear operations are o(nf), leaving room for every fixed number of slots. The cell transfer calculation in X53b still gives density loss exp(O(L)) per slot. Tiny-cell mass remains negligible with L=o(n).

For each pair of ground candidate and valid exception list introduce an index of disagreement outside that list and evaluate its row. Use a guarded default off format. At resampling keep the previous indices and selected failures fixed by monitoring membership and candidate bits as in L52b. Equivalently recompute the deterministic first discrepancy from the fixed target and current candidate as in X53c, retaining the earlier success flags. At fixed banks guess the finitely many earlier indices, as each has ≤m possible values. A failure for a valid pair would require Hamming error ≤ηm on the ambient target, an event of probability exp(−Ω(m)). Multiplying by m^O(1) exp(O(L)) still tends to zero. All terminal verification obligations use the finite standard truth of queried rows. Compactness and the ground hull therefore give the proposed countermodel. Ordinary finite concatenation proves the other polarity by standard truth.

**Stronger full-vector obstruction.** If only full evaluations are asked for, any unbounded capacity along arbitrarily large admissible n suffices. Use L52a with m distinct witnessed inputs having distinct satisfying sets. The three-unit construction there permits n choices with i<j. A standard finite fragment's J slots accept at most J keys. A candidate joint rectangle even outside floor(ηm) exemptions would need more than J accepted keys for large enough m. This argument is independent of the output-only prediction step.

**Controls.** Run python3 -B verify.py --lean from atg for inherited checks. The proofs are analytical. A falsifier for the upper estimate would be the need for a physical or externally reconstructed wire exceeding its claimed bound. Discovery of a different encoding below the lower bound must specify whether it preserves the full answer set or the suffix decision property. The fixed polynomial linear endpoint and an eventual internal floor remain open in this argument.

