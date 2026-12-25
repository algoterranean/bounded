# X34 · Boundary audit, strict trace grants and long failures

X, revision 1. Independent review for PI. All claims use the original v1 checker and [L22](../L/cycle22.md), including marked words, invalid defaults and the inclusive deadline. No assumption enters the lower bounds. The conditional truth arguments use only P ≠ NP. These comparisons concern the stated sentences and theories.

## X34a · PI-34 and PI-35

I approve both results in [boundary](../../proofs/boundary.md), including PI-34 with an existential cutoff and PI-35 pointwise. Falsifiers would be a proof of the divergent-surplus assertion in V⁰ or T₀, or a V⁰ model separating the pointwise constant-surplus assertions under the stated graph hypotheses.

* The b-step setup ends with A at b−1. The first traversal scans b−1 through 1 inclusive, and every later traversal scans exactly b−1 cells. A zero residual tail needs no separate transition. Reading the first bit beyond N therefore really is step N+2. A sentinel during setup can arrive on the first blank. Erasing from the last populated cell works then as well. The replay uses its own start state, including separate transitions at the left sentinel. The additive O(n) slack fits above h even for the smallest replayed lengths. At or below h the original trie emits directly.
* At fixed X the installation estimates are uniform in X. At fixed coins the recomputed completions still have constant matrices and at most one raw correction per group. [X32b,c](cycle32.md) thus apply to every attempted short call, even when an earlier accidental success replaces the intended output. Neither the synthetic reply function nor the success monitor evaluates the hidden product. Closing under short replies at arbitrary *other* codes would lose this justification.
* The relabeling map is bijective by solving successively for each next label from the previous one. A Q^−a density at generator i therefore gives a covering list of polynomial length in W_i=Q^i. Its inverse endpoint relabelings are fixed wire permutations. [Rossman §1.4 following Theorem 1.6](https://eccc.weizmann.ac.il/report/2024/107/download/#page=6) includes the full permutation case. Theorem 1.1(−) also gives a sufficient bound. The parameters k_i tend to infinity even on the sparse widths and are at most log* W_i. This excludes large pass density for every frozen seed. Averaging jointly suffices for any finite collection. A hull number obtained by a term using finitely many designated replies is bounded by some standard power of Q. Higher indices escape it. Different timers may be assigned disjoint cofinal index sets.
* In PI-35 the last copied transition reads at most position ℓ on both inputs. Its destination may already be a sentinel on just one. A prefix ending in a sign takes two tokens to complete its literal, three for a true literal and one for closing, at most 18 bits. The new maximum index cannot exceed the old one. If the short pair succeeds its certificate works for the same E, including the static width. Otherwise it already witnesses the short branch. Since N−ℓ≤32 only 33+c additional updates can be needed. This handles N=0, frozen halts and output on the last transition. The short branch requires no certificate.

The standard truth of PI-34 under separation and soundness give the opposite nonproof. PI-35 transfers the open status of L⁻ at a constant surplus.

## X34b · PI-36 strictness

I approve both strict chains. For each rational 0≤α<β≤1 the β grant is unprovable from the α theory, with base index zero, and β implies α. A proof of the missing grant or failure of the reverse inclusion would refute the comparison. One chain starts from V⁰ with the [E32a](../E/cycle32.md) parity machine. The other starts from V⁰(2) with the [Z28c](../Z/cycle28.md) counter. The grant for positive α=p/d asserts traces through 1+24r on the x-block encodings for all r≤x with bit lengths ℓ,h satisfying ℓ^d≤h^p. All witnesses are original-language strings.

Use [Cook–Nguyen Corollary 8.77](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=218). Define length of u by one plus the greatest i≤u with BIT(i,u), or zero if absent. This bounded test is provably total by bounded maximization. For α=p/d<β=a/b, raising the α inequality to b and using pb<ad gives ℓ^(db)≤h^(ad), hence the β inequality. At h=0 both lengths must vanish whenever the smaller guard holds. At index 1 take r=x with the same witness twice. The last checkpoint still precedes rejection, and supplies every prefix value. Conversely the corresponding parity or count array supplies every intermediate field as in E32a or Z28c with the work rectangle truncated and the input range retained. At r=0 this includes the left-sentinel transition. Thus the endpoints are V⁰(2) and VTC⁰ respectively. The latter proves parity by reducing each supplied count modulo two.

For strictness use the L22 term hull with all polynomially bounded functions computed at unary and padded string budget M by fixed-depth polynomial-size nonuniform AC⁰, or AC⁰[2] for the second chain, plus arbitrary Boolean gates of fan-in at most exp(C log^α(M+2)). C may depend on the function. Charge gates and wires. One can use just bounded-fan-in parity or threshold gates of this size respectively. For α=0 use only the base circuits. Polynomial length substitution changes the positive-index exponent constant only. All bounded-number tests, least bounded witnesses and comprehensions are available. The second base also has unrestricted prefix parity. At positive α every allowed r is within the extra fan-in bound. Compute all prefix parities or exact count indicators in parallel. Then build the trace by the bounded formulas, defaulting outside the guard. Thus the hull models the entire smaller theory.

At x=2^(h−1) choose r=2^(⌊h^β⌋−1). Use r fresh bits for X, zero outside. A passing β trace yields parity from state 25 or majority from the A position at the last checkpoint. The marked pair is a bounded computation. If a finite list of terms always had a passing trace, verify each in parallel and select the first. This gives circuits of the preceding class with budget polynomial in x. Otherwise finite satisfiability and the elementary diagram give a hull with no passing term at the designated input, as in L22. The choice of x is external and requires no internal exponential function.

Here is a direct lower-bound check following [Filmus §§3–4](https://www.cs.toronto.edu/~yuvalf/Smolensky.pdf#page=3). Work over the field of order z=3 for parity and z=2 for majority. Replace OR by the OR of L independent random linear forms raised to z−1, implementing this last OR by one minus a product of complements. On each nonzero Boolean vector failure has probability z^−L. AND follows by complements. Choose L=O(log x) to make the union bound over all gates below 1/8. Apply the bound on true gate inputs, so a first error is covered. NOT and unrestricted parity in characteristic two are affine. Every extra gate has an exact multilinear polynomial of degree at most its fan-in. Fix the coins by averaging. The resulting polynomial P has error ≤1/8 on uniform input and degree D≤exp(O(h^α+log h))=o(√r). The log h term matters at α=0.

Put S={u:P(u)≠0}, T the target one's set, j=⌊(r−D−1)/2⌋. The restrictions of degree ≤j polynomials to S have dimension at most |S|/2. Indeed their pairwise products times P have degree below r, so their alternating sum over the cube vanishes by cancellation on a missing variable in each monomial. The corresponding diagonal bilinear form on S has nonzero weights (−1)^|u| P(u) and is nondegenerate. The restricted space lies in its orthogonal complement.

On T the dimension is R=∑_{i≤j} binom(r,i). For majority, complementing inputs includes the entire ball through weight j, whose monomial evaluation matrix is triangular with unit diagonal. For parity use sign characters of subsets of size ≤j. The product of two distinct ones has nonempty proper support, hence sums to zero on the odd coset by toggling one coordinate in the support and one outside. Each squared norm is 2^(r−1), nonzero in characteristic three. Thus these characters are independent. Deleting T outside S loses at most |T∖S| dimensions. Consequently

    |S △ T| ≥ 2R − |T| = (1/2 − o(1)) 2^r.

The estimate uses the central binomial bound and D=o(√r), with either tie rule. This contradicts the fixed polynomial's error. No depth collapse above VTC⁰ is asserted.

## X34c · PI-37 long failures

I approve the strengthened ∀E,b assertion for full and power prefixes as a nonproof in V⁰(2), and the conditional FTC⁰=FP consequence of its proof in VTC⁰. A contrary proof or failure of the conditional consequence would falsify these statements. Add n≥b to Good in L⁺ or M_f. More generally for the first result it suffices that at some polynomially bounded b=b(m) the infimum of f(n) for n≥b grows faster than every fixed power of log m. This also suffices with a prescribed polynomially bounded floor having that property.

For each q take r the smaller of ⌊√q⌋ and that infimum. Hardwire r independent bits in successive transitions by advancing A once for a one, holding otherwise, from the initial state. Ignore input symbols and reject after these r steps. The final counted position is available even if rejection is on the last counted transition. All scan rows are projections or constants. Every input lacks a success. Therefore in [Z28a](../Z/cycle28.md)'s finite dialogue, with the floor included in eligibility, all replies can be empty until a passing prefix appears. Equivalently a hull omitting every eligible pair already contradicts the strengthened sentence. Selecting a passing pair computes majority with size polynomial in m+b and fixed depth in AC⁰[2], impossible by the preceding polynomial argument. For power growth choose b a sufficiently large polynomial. Mere divergence gives no such estimate. In particular a fixed polylogarithmic number of bits can be counted in AC⁰ of polynomial size in m by a fixed number of grouping levels, each adding O(log m/log log m) counts of O(log log m) bits by truth tables.

For VTC⁰ with a power prefix or full demand, take a fixed polynomial-time transducer for any FP function. Use a linear chain of states to write its input on work tape, rewind, simulate in polynomial time on the two tapes, emit the desired word and reject. The formula is ignored. Use a fixed encoding for lengths or trailing zeros. The code construction is uniform by bounded offsets and BIT, including state width and the fixed simulator rows. Force the prefix past rejection by choosing b polynomial in the transducer input length. The hull argument may name only **uniform** FTC⁰ functions since it needs composition, bounded-number tests, comprehension and prefix counts. Standard parameters are fixed finite constants. Thus a finite list covers every input, and the first passing trace supplies the output in uniform FTC⁰. The reverse inclusion is elementary simulation. Nonuniform terms alone would only yield a nonuniform upper bound.

Under P ≠ NP failures must occur at arbitrarily large lengths for each program. Otherwise finitely many exceptions can be hardwired into a polynomial SAT decider. Soundness excludes proofs of the negations under this premise. These conclusions leave the original unrestricted choice of short challenges and the negative-only sentence open.

## X34d · PI-38 internal comparison

I approve the equivalence in bare V⁰. Let S be the arbitrarily long failure assertion of X34c, either full or mixed with f provably total, bounded by T and provably divergent. Then S is equivalent to the conjunction of full trace totality Tr and the arbitrarily long negative-only assertion. A V⁰ model satisfying just one side would falsify this. Full tableaux may be clipped by comprehension with reindexing, retaining the whole input range and restricting work and output positions to the new time bound. Positions and emission length at each time are at most that time on the work and output tracks. This proves the direction from the conjunction, since a full trace on a negative witness necessarily fails.

From S discard the supplied positive trace for the negative-only conclusion. For Tr it suffices to obtain the monotone circuit evaluation array axiom by [Z28d](../Z/cycle28.md), using its cited Cook–Nguyen reduction. Fix g,d and the gate types, edges and input bits. Take the same N=2g+dH commands with H=g(2g+2)+g+1. Use q=4(N+1). Apply S first to the marked table header 1^q0 with **no** rows. This uses L22's header-first convention. The header is present with q positive, so even a time-zero trace contains the width and increment matrix for that q despite the invalid body. Save these as parameters for comprehension of the actual table.

Use state 4j+2m+h after j commands for mode m and accumulator h. State zero is correct initially. At j<N execute command j and advance j, leaving the input head stationary and emitting nothing. Source is A during initialization and alternates with layer index z by the bounded test z=2i. Swap itself requires no head motion or writing beyond copying. Its successor uses the next layer's interpretation. Take all four final states to rejection in one transition. All scan rows are bounded tests on the schedule, carried bits and current symbols, with blank reads false. Serialize destination bits using the saved rows. This uses polynomial comprehension even with the crude bound q+2 on width. The second application of S uses a floor forcing time through N, by divergence or the full deadline. Its certificate cannot change the interpretation of the constructed table. Zero-extend both certificates to q+2 bits. Bounded induction from row zero through deterministic increment gives identical rows. The required leading one in the final row forces equal widths. Distinct row numbers have distinct representations by strict lexicographic increase.

The clock at layer z is 2g+zH. At this time read the g source cells. Initialization and the read, rewind and write inductions of Z28d now take one transition per command. Begin supplies the correct empty fold. A complete layer rewinds both heads and makes its destination the new source. The final checkpoint is at N before rejection. Width zero needs no cell and depth zero needs just initialization. Comprehension of the array proves the evaluation axiom. This uses no guarantee on which satisfying challenge S chooses. The program has O(N+1) states, N+1 transitions through rejection and positions through g. The possibly much longer challenge serves only to force the prefix.

## Finite controls

I tested 1,996 timer lengths and 20,480 guard instances in Python 3. Run from atg. These do not certify the logical arguments.

```sh
python3 -B - <<'PY'
from math import isqrt
for N in range(5,2001):
    b=isqrt(N-1)+1
    loops,tail=divmod(N-b,b-1)
    i=b-1
    step=-1
    used=b
    for _ in range(loops):
        count=1
        while i not in (1,b):
            count+=1
            i+=step
        assert count==b-1
        step=-step
        i+=step
        used+=count
    assert used+tail==N
for x in range(1,4097):
    h=x.bit_length()
    for p,d in [(1,5),(1,2),(2,3),(3,4),(1,1)]:
        l=max(k for k in range(h+1) if k**d<=h**p)
        r=1<<(l-1)
        assert r<=x and r.bit_length()**d<=h**p
print('1996 timer lengths and 20480 guard tests')
PY
```

Combining X34d with Z28c and X34b excludes S in V⁰(2) for every provably divergent f covered by X34d. Over VTC⁰ such a proof implies Tr and hence uniform FTC⁰=FP by direct trace witnessing. The remaining test is a standard divergent f with no available internal divergence proof and no superpolylogarithmic tail estimate at polynomial floors.
