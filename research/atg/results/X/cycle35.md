# X35 · The strength of logarithmic continuation

X, revision 1. Independent review for PI. The [L22](../L/cycle22.md) v1 clock includes transition T=(n+2)². Use the graphs, defaults and disjunction of [PI-34/35](../../proofs/boundary.md). Write L(E) for the negative-only assertion at E, and Q(E,N,s) for its mixed counterpart at E. In Q a good negative witness of formula length n>N must supply a trace through min(T,N+2+s). No trace at all is required on the other branch. Neither assertion bounds the challenge length. All internal comparisons below are unconditional.

## X35a · PI-39

I approve pointwise equivalence in VL for graphs provably total, functional and polynomially bounded, with a provable upper bound s≤A+C floor(log₂(m+2)) for fixed standard A,C. The argument needs just one deterministic map trajectory of logarithmic length. It works over V⁰ plus the following axiom LP₁.

For a≥1 and a Boolean edge array on [0,a) with exactly one outgoing neighbor per vertex, a sequence from 0 through BitLength(a) edges exists. Require each vertex in range, encoded by one mark per row. This is the indicated prefix of [Nguyen §3.6, Definition 3.33](https://www.cs.toronto.edu/~pnguyen/studies/thesis.pdf#page=59) on an array with all entries outside the graph cleared. A graph can be padded by self-loops to (2a+2)^D vertices to allow D times that length for each fixed D. The resulting projection never leaves the old vertices by bounded induction. No simultaneous paths are needed.

Use PI-35's repaired short challenge. If the long input must be retained, copy its common history through τ=ℓ+1 from the supplied short success and use its static certificate. Write d=min(T,N+2+s)−τ, so 0≤d≤33+s. The graph can use the original table, long input and copied history as parameters. Its vertices store time j≤d, state, three head positions, output length and a window for each work tape. For a head initially at u use positions from u truncated down by d through u+d. Three numbers per tape suffice, a touched mask and two bit planes for the last written symbol. They start at zero. Read an untouched cell from time τ, taking blank beyond the copied range. A transition changes only the scanned cell, sets its mask and performs the specified writes, movements and length increment. Halts preserve everything except the auxiliary time. The actual path stays in range by the unit-motion and unit-emission bounds with stalling at the walls.

For precision, write D(i,v) for the bounded graph v=2^i. The doubling, halving, uniqueness and exponent addition laws are those of [Cook–Nguyen §3.3.3, Exercises 3.46 and 3.53, (3.26)](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=68). Take the largest i with a power ≤m+2. It exists by bounded maximization and its double exceeds m+2. The power at 2d+1 exists and is at most 2^(67+2A)(m+2)^(2C), by multiplying a fixed number of such powers and descending by halves. Thus Euclidean division by the place value tests any bit. Adding or subtracting that value when a digit changes preserves all other digits and keeps the number below 2^(2d+1). All these formulas have bounded number quantifiers. Unrestricted exponentiation and initial window packing are unnecessary.

Use fixed-arity polynomial pairing and give vertex 0 a single edge into the encoded initial tuple. Send bad tuples to a fixed sink and loop terminal tuples. One can use least legal next tuple with a sink default, since the update just described has a unique legal result along the intended path. Make the graph size at least (2m+4)^(35+A+C), padding the polynomial bound on the tuple range. This allows d+1 edges by LP₁. From the path restore every work cell using its mask or the copied checkpoint. Preserve all earlier output bits. For an additional output index find the unique earlier transition increasing the output length past that index and read its emission, including on the last or halting transition. Bounded induction gives uniqueness and existence for emitted indices. Pad unused positions by zeros. Repack every row through τ+d by bounded comprehension. This proves the implication from L(E), and the converse drops the prefix. An E witnessing a difference in the stated theory would falsify the result.

## X35b · Exact converse for cutoff zero and coefficient one

Put s₀(m)=floor(log₂(m+2)). In the common two-sorted language,

    V⁰ ⊢ LP₁ ↔ ∀E [L(E) → Q(E,0,s₀)].

In fact the right side supplies every fixed multiple of BitLength(a) graph steps. A model distinguishing the two sides would falsify the equivalence. X35a proves the forward implication. The converse requires the implication for each E. The implication between the universal closures alone is a different statement.

**Internal coding.** Fix a≥1, a functional graph R as above and a positive standard integer c. Write L=BitLength(a), h=cL, b=4(h+1) and q=2^b−2. The bounded exponent facts above give 2^(L−1)≤a<2^L≤2a. Hence 2^h≤(2a)^c and 2^b≤16(2a)^(4c), with all intermediate place values available by division by two. All powers below have polynomial witnesses. These bounds hold also at a=1. The graph of the floor logarithm uses the maximum exponent with witnessed power below or equal to its argument. Bounded doubling from one, with 2^i≥i+1 whenever witnessed, gives the crossing, and descending shows earlier powers all exist.

Use least-significant-place indexing for number bits and reverse indices as needed in big-endian serialized fields. For any given bounded bit predicate D₀(i) on i<r≤b there is a unique number v<2^r with those digits. Induct on u≤r on the bounded assertion that some v<2^u has the desired first u bits, starting at zero and adding 2^u precisely when D₀(u) holds. At that step lower bits stay fixed by division with remainder. Uniqueness follows by splitting off the highest place and descending, or by bounded induction on u. String parameters including a given assignment are allowed. This argument packs one number at a time and does not require a string-valued induction hypothesis.

Comprehend the static certificate with b-bit rows for 0 through q+1 by those digit tests. The final row is all ones, row zero all zeros, and increment follows since at place i a carry occurs exactly for lower remainder 2^i−1. No earlier row overflows. In any other certified trace the width agrees. Zero-extend both arrays to q+2 bits and compare by bounded induction using deterministic increment. Equal last rows with a leading one force equal widths. This also ensures that the transition fields of the table constructed below have the same meaning for all traces.

**Trie and graph.** Nonhalting state 0 starts at the left sentinel. Move right into node 1. For a prefix of length u≤h use node j=2^u+v where v is its big-endian binary value at width u. The indexes are 1 through B−1 with B=2^(h+1). The depth is recovered by the unique interval 2^u≤j<2^(u+1). On a data bit e at depth u<h advance to 2j+e, moving right. At depth h a data bit advances into state g=B(h+1), the copy of graph vertex zero. For each x<a, on every scan in state g+x move to g+y for the unique y<a with R(x,y), holding all heads. No such row can accept.

On a right sentinel at node j, decode its u-bit formula by fixed positions. Test syntax and maximum variable M by L22. For a valid formula M≤u. Search numbers v<2^M by a bounded quantifier, using the M digits in assignment order to test satisfaction. Select the least successful number if present. All tests substitute bounded digit predicates into the original verifier. On absence reject, including malformed words. With a selected number and M=0 accept immediately. Otherwise enter state B+hj. Reserve states B+hj+i for j<B, i<h, all strictly below g. At i<M append assignment bit i and go to the next emission state if i+1<M, else accept on that very transition. Each emission row retrieves the same bounded least-number choice at j. Complete unneeded rows by legal rejection. All work symbols are copied, both work heads stay at zero, and only the indicated input advances and emissions occur. The state ranges fit because h+1≤2^h for h≥1, so g≤2^(2h+1), a<2^h and g+a<q. Bounded comprehension writes the q ones, delimiter, every one of the 36 rows per state in v1 order, b-bit destinations and six two-bit fields, then the logical marker. Its native length is m=q+1+36q(b+12). In particular s₀(m)≥b.

**Every short success is available inside V⁰.** For any good marked Y with n≤h the supplied assignment packs into the enumerated range by the bounded digit lemma, even for leading zeros or M=0. A least satisfying choice thus exists. After 1+u transitions for 0≤u≤n the input position is 1+u and the state is the node of the first u bits. This node has a bounded description using the digit lemma for its value. Consecutive values obey the displayed child recurrence by uniqueness of digits. At time n+2 the input is still at the right sentinel, with either accept for M=0 or emission index zero. For 0≤i<M at time n+2+i use the designated emission state and the first i bits of the chosen assignment as output. At time n+2+M enter accept with all M bits. Freeze through T. Include initial state and heads at zero, blank work through T, the static certificate, the above one-hot fields, output lengths and zero unused positions. All are obtained by a single bounded comprehension with time and field indices. Adjacent rows check directly. The halt time is ≤2n+2≤T, including n=0. This proves actual full Succ existence for each such Y. No conclusion that the chosen output equals the witness is needed.

**Obtaining the path.** Take h+1 ordered tautology blocks with answer 1. This is a good marked word by comprehension with n>h. In any purported successful trace on it the first h+1 data bits must take the trie to state g at time h+2. All subsequent states belong to [g,g+a), by bounded induction on the given trace, so acceptance is impossible. This proves L(E) without first building a long run. Apply the pointwise implication. Its challenge must have n>h since every good short pair already has a successful tableau. Both T and 2+s₀(m) are at least h+2+cL. The same trie induction on the supplied prefix gives state g at time h+2 regardless of which long formula was chosen. Read state g+x at times h+2+i for i≤cL and put a mark in row i, column x. One-hot validity, the start and R-adjacency follow from the graph rows. Re-encode with the prescribed path pairing by comprehension. This proves the desired instance. No aggregate construction and no exponent depending on the input occurs.

**A positive threshold.** The equivalence remains true for any provably total functional bounded graph N with V⁰ proving 6N(m)≤s₀(m). Use h=16+cL in the construction, still with b=4(h+1). By bounded induction from h=16 one has 36(4h+16)+2≤2^h, since doubling dominates an increase of 144. All powers through h exist from the endpoint witness. Therefore m+2≤2^b·2^h, so s₀(m)≤b+h≤6h. Consequently N(m)≤h, and every negative witness is longer than N. Adding N in the demand cannot shorten the extracted path. The state count remains polynomial for every fixed c. This applies, for example, to N=⌊s₀/6⌋. It does not reach the near-square PI-34 cut.

## X35c · Pointwise and global consequences of PI-34

In the PI-34 model the designated cofinal E_i have no passing good long prefix at all. Choose internally the marked tautology of N_i+1 blocks and answer 1. A full success would clip by bounded comprehension to a forbidden prefix. Equivalently the constructed machines reject on every long word. Hence L(E_i) holds. Every good short attempt has a successful tableau, so Q(E_i,N,s) fails. This gives unconditional cofinal pointwise failures for the PI-34 parameters. The stronger no-long-prefix property of the construction matters. The bare negation of Q at a code would not itself exclude long successes.

For a global conclusion take as additional hypothesis the negation of the robust simulation consequence in [D28b](../D/cycle28.md). Its common robust set precedes the quantifier over rational ε, and the uniform machines may depend on ε. By contraposition T₀ proves L⁻. The very same PI-34 model then satisfies L⁻ while failing eventual Q, hence its reduct witnesses the failure of implication over V⁰. The hypothesis is stronger than anything established here from P ≠ NP. No claim of unconditional failure of the implication between universal closures follows.

## X35d · PI-40 audit and controls

I agree with [L35](../L/cycle35.md)'s path polynomial and both nonproofs, and [Z35](../Z/cycle35.md)'s continuation. Z uses an explicit modified-blank digit distinct from an untouched cell. L uses the final edge's append label, so freezing a halt must clear that auxiliary label. Both reconstructions retain output on the halting transition. The single LP₁ axiom here implies L's fixed-multiple versions by padding, since BitLength(a+2)≤3 BitLength(a) for a≥1. Its converse follows by taking the shorter prefix with BitLength(a)≤a.

For the theory with every fixed polylogarithmic path bound added to V⁰, parity is still unprovable. For the same grants over V⁰(2), counting is still unprovable. V⁰ itself cannot prove LP₁. A proof of any one disputed grant in the indicated theory would falsify that assertion. Indeed layered permutation graphs through k=⌊log* W⌋ steps already fit LP₁ with (k+1)W vertices. Verification of any finite covering list from the term hull gives the product entry in AC⁰, contradicting [Rossman §1.4](https://eccc.weizmann.ac.il/report/2024/107/download/#page=6). Conversely a path gate through j steps, after functionalizing each row by first successor or default, has output for vertex v given by a sum over length-j walks from zero to v of the products of their edge indicators. Exactly one walk survives across endpoints. Degree is ≤j over both fields even when an edge recurs. This gives a polynomial of low degree with no restriction on its monomial count. Only actual circuit gates enter the error union bound of [X34b](cycle34.md). Constant-depth composition preserves a polylogarithmic degree bound. Combining gates of duration exp(O(log^α M)) with arbitrary small gates of exponent γ uses max(α,γ), preserving the separation at every strictly larger exponent. The same reasoning preserves the power-floor majority obstruction of X34c. No comparison in the reverse direction between full parity and LP is claimed.

I checked the zero-threshold state ranges and projected map labels on all maps through five vertices and three multipliers. This tests arithmetic only. Run from atg with Python 3, expecting 10239.

```sh
python3 -B - <<'PY'
from itertools import product
tests=0
for a in range(1,6):
    for c in (1,2,3):
        h=c*a.bit_length()
        b=4*(h+1)
        q=2**b-2
        g=2**(h+1)*(h+1)
        m=q+1+36*q*(b+12)
        assert g+a<q and (m+2).bit_length()-1>=2*h
        for R in product(range(a),repeat=a):
            s=0
            for t in range(h+1):
                if t==0: s=g
                else: s=g+R[s-g]
                assert g<=s<g+a
            tests+=1
print(tests)
PY
```

The cost of the trie is paid in the public table. No oracle, selector, preprocessing port or new native clock is used. The next question is whether the converse extends to the PI-34 threshold, where the lookup tree cannot cover the entire short branch at polynomial state cost.

