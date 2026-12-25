# G82 · Sparse comparison inside the parity device

Cycle 82. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [X75](../X/cycle75.md), [G76](cycle76.md), [G80](cycle80.md), [E80](../E/cycle80.md), [X81](../X/cycle81.md). Parts a,b concern the local circuit model only. Part c concerns a proof criterion for v1. No computational separation is assumed.

## G82a · E80c independent audit

I pass E80c under the dimension conventions of [PI-83](../../proofs/collection61.md). Retain the exact gate cap n², u=ceil(√n W)≤m≤n with W dominating all fixed log powers, and T′=o(u). The extra simultaneous grant is a rectangle of all gate vectors on T′ words specified by edits to one supplied base. Individual positive words still admit witnesses.

In the padded square of side s=2^ceil(log₂√n), the rank-one outer product for a single active edit has exactly its addressed entry set. An inactive edit contributes zero. Over the binary field the sum is the toggle matrix. The seven-product identity checked in E80c has the correct four outputs by distributing its products, with cancellation in pairs. The input and output linear combinations at each recursive node cost O(b²) gates at side b. Thus at b the largest dyadic integer through min(q,s), including sums between blocks, each row costs O(n q / b^η) for η=3−log₂7. The address construction, word tests and priority bring the total to

    O(T′q s log n + nT′q / b^η + nT′ + (T′)²).

For T′q=O(n) the first, third and fourth terms are o(n²). On b≤C the second term is O_C(nT′) eventually. On b>C divide by n² and bound by O(C^(−η)), then let C grow. Every intermediate linear combination down the recursion is parity on one side's inputs. Every intermediate sum up the recursion is parity on scalar products of such parities. Internal gates of the XOR gadgets are bounded functions of the corresponding intermediate values. This gives polynomial-size shallow descriptions even when every wire is exposed.

For fixed fragment size J, E80c's L=Θ(n log n), K=ceil(n^(3/2)/u) give LK=O(n² log n/W) and L/√K=O(u log n/√W). The trit cap multiplier ≤2 W^(1/16) up to rounding preserves o(u) in the latter loss. The monitor records the compressed argument, all guards and auxiliary inputs within O_J(n log n) bits. Guess at most JT′ current decision bits only in the upper bound. The only witnessed batch operations are scalar, so the degree remains O_J((u+√n+1) polylog n). The rest follows by X75b's conditional argument, spelled out below for a larger payload. The model supplies no new comprehension scheme.

## G82b · A larger edit budget by checking one candidate exactly

**Proposed extension for independent review.** With G82a's conventions replace T′q=O(n) by T′q≤nV where

    V≥1,     V=o(n^(2η/5)),     W²/V³ dominates every fixed power of log n.

Use the G76b normalization for inactive, malformed and repeated positions, and the same admissible dimension sequences. In a model of the true universal shallow parity base and in its V⁰(2) reduct, at one n above all standard numerals there is a correct total represented SAT device of size ≤n². There are individual positive witnesses, the full simultaneous evaluation grant on every specified edit rectangle, and auxiliary ordered circuit evaluation through u gates and u inputs. Yet one represented m-row list has no submission of u distinct correct decisions. The X75b variant requiring an increasing tuple of r=o(u) errors also persists. Ordinary finite concatenation gives the opposite polarity at every standard floor. The statement makes no joint assignment grant. A universal derivation forcing submission under these grants, or a failed gate or installation bound, would refute this extension.

For example take W=n^0.12, V=n^0.06, T′=floor(√n), q=floor(n^0.56). The new budget also permits arbitrary fixed polylogarithmic V for any allowed W. The same level of slack in u is still needed. [G80a](cycle80.md) remains an obstruction to the present proof at u=ceil(√n).

**Fast comparison.** For q>n^(2/5), G82a already costs o(n²) because b≥n^(2/5)/2 and V=o(n^(2η/5)). For smaller q we use fixed linear maps on position bits. The following argument is external and chooses the layout independently of the edit data and the circuit query.

Let p=ceil(log₂ n), d=ceil(log₂(4q)), R=ceil(3q log₂(n+2)). Choose R independent uniformly random binary d by p matrices. For a fixed nonempty set S of a≤2q distinct positions, one matrix h gives an expected number of colliding unordered pairs equal to binom(a,2)/2^d < a/4. Indeed the difference of any two position vectors is nonzero. If every bucket has even size there are at least a/2 colliding pairs. Thus the probability that every bucket is even is less than 1/2. There are at most (n+1)^(2q) sets to consider by sorted listing with padding. A union bound gives a fixed family for which every such S has an odd bucket somewhere.

Define σ(v) to list all bucket parities of the n-bit vector v over the family. Its length H is O(q² log n). It is linear and separates any two masks of weight ≤q by the preceding property on the support of their difference. Use this one fixed family in all stages. These finite nonuniform wiring choices are permitted for the existential local circuit, and supply no advice for a native search refuter.

At a stage form v equal to the circuit input XOR the decoded base. For each h and bucket, a parity over its prescribed positions computes the corresponding bit of σ(v). For each stored row compute σ of its mask by taking the parity of active edits whose address maps to the bucket. Repetitions cancel automatically. Compare syndromes and choose the first active row with equal syndrome by parallel priority gates. If there is none, reject the match. Otherwise multiplex its q tagged addresses and reconstruct its single mask exactly by equality against each position followed by parity. Require equality to v before accepting the selected decision. If v really occurs, every candidate has the correct mask by separation and the first is the correct priority choice. If v is dense, a spurious syndrome hit is harmless because of the final exact check.

Including the fixed linear maps, bucket comparisons, partial parities, multiplexing and final exact test, a loose upper bound for all additional gates is

    O((n+T′q) q² polylog n + (T′)² + nq log n) = o(n²).

Indeed q²≤n^(4/5), 2η/5<1/5 and T′=o(n). All partial parity trees have shallow parity descriptions on fixed subsets. Partial AND and OR trees, priority flags, the selected address multiplexer and the exact check add only constantly many such layers externally. Mask raw inputs before stage arithmetic after any earlier hit. The construction never needs to infer edit lists from uncompressed words.

**Installation and the upper count.** Pad the stage payload to L=Θ(n V log(n+2)) trits, including the base, normalized edits, tags, mode and all decisions. Use

    A=n²u²/L³,      K=ceil(n√L/u),      b_i=ceil(A^(i/(32(J+1)))),      b₀=2.

Here L≥n, K≥√L, A≤n and A dominates all fixed log powers. The identities LK=Θ(n²/√A) and L/√K≤u/A^(1/4) give o(n²) gate cost per bank including X75b's tensor check of order h≥2. The conditional cost O_J(L polylog n/√K) and trit near-tie cost O_J(L b_J/√K) are both o(u). In the upper estimate fix the check digits. Previously enabled decoded wires are functions of single systematic blocks followed by shallow operations. The new comparison satisfies the same description. Guess at most JT′=o(u) decision bits and retain the scalar witness tests only. Thus D=O_J((u+√n+1) polylog n) as in G76b. For the binary threshold B=n^(1/4−o(1)), the sum of the ceilings of 8(D+1)b_(i−1)/b_i and of 8(D+1)b_J/B, multiplied by log n, is o(u). This proves X75b's upper probability 3^(−Σ L_i) 2^(−m+o(u)) for each patched prefix event.

In the lower estimate restore random check digits. The normalized requests, scalar requests, auxiliary circuit inputs and protected guards give exp(O_J(L log n)) monitor cells. On the frozen complement the earlier evaluations can be replayed at the installed prefixes, leaving later arithmetic disabled and raw fields exposed. The new comparison is shallow in exactly these fields. Equality of the compressed records fixes all edits and hence all earlier words and true answers. With the same cutoff exp(−L log³ n), [A57b](../A/cycle57.md) and X75b give conditional mass at least 3^(−L) exp(−o(u)) for the actual required record. These factors cancel the upper slot costs under conditional installation. The O(m 2^(m−u)) patches leave an exponentially small discrepancy failure probability, also with the quarter-Hamming margin and earlier tuple guesses of X75b. Its compactness and term hull argument applies because the selected row is always checked exactly, every represented row matches by its own stage and all later stages leave that trajectory unchanged except for exposed raw fields. The standard circuit built for each finite fragment need only be correct at requested words.

**Comparison.** E80c reconstructs every mask. The new small-q step exploits the fact that the physical circuit answers one input even though the grant returns many full traces. The parent indices in doc/RESULT.md, doc/PROVED-RESULTS.md, doc/plan/tensor_pv1/00_PLAN.md and doc/paper/pv1/README.md concern different proof and simulation questions. No literature priority is claimed. A next test is to reduce the number of parity buckets while keeping every intermediate wire shallow.

## G82c · Independent review of X81c

I pass the criterion with the positivity and syntax conventions in [A79b](../A/cycle79.md) and [X78](../X/cycle78.md). For T=PV₁ and J the true unary NP totalities, T+J proves L₂ iff some fixed finite portfolio and fixed polynomial bounds give, for all sufficiently large Q, some q in [Q,Q^d], a bounded positive F and a short ePK proof of X81c's conditional exclusion of Bad(E,Z). Z ranges freely over lists of the specified shape, and all graph certificates for evaluating the test stay free. No seed density is assumed.

Forward, [PI-99](../../proofs/catalogue75.md) gives a bare conditional derivation with a common positive family. Include its deterministic term on the identity padding and empty hint. Bad includes failure of that very term, contradicting the conditional conclusion. Translate the bounded graph implication and substitute only F and the guard computation for generating F. Discharge its closed graph by explicit evaluation. The other graph assumptions stay in the target. All lengths are polynomial for each fixed portfolio.

Reverse, use one J premise checking q, F, a verifying assignment and the syntactic proof on unary Q. A fixed later q accommodates the finite exceptions with an enlarged bound. In a model with a perfect table, [PI-89](../../proofs/induction65.md) gives bounded induction. Relabeling the halt states permits padding from Q to q. The actual graph tapes exist and the checked ePK proof is sound internally at their assignment, so Bad is excluded on every represented list. But all attempts fail on a perfect table at every permitted padding. With one common index of t−1 bits and t fields of B−1 bits, the decoder has tB−1 input bits and tB output bits. Internal weak surjective pigeonhole gives an omitted tuple, forcing at least one failed roundtrip per index as in [D79c](../D/cycle79.md). This gives Bad, a contradiction. No transfer of decoder nonmembership to standard tuples is needed.

For X81c's last bare control, a family named in a bare theorem must have an actual formal presentation, e.g. a PV term with standardly positive outputs. The nonuniform choice of F in the proof-size criterion is legitimate because the unary premise includes both F and its verified assignment. The conservation and length-filter comparisons in doc/plan/tensor_pv1/84_CONSERVATION.md and 298_LENGTH_FILTER.md do not establish such a proof lower bound. The criterion leaves direct nonproof under P ≠ NP open.

## Reproduction

Run python3 -B verify.py --lean from atg for the inherited checks. The following finite control uses a linear syndrome with kernel the span of the all-ones vector of length five. It checks all ordered pairs of masks of weight ≤2 and all query words, including 496 false syndrome hits. It prints G82 8192 496. The control checks the selection step only.

```python
from itertools import product
def syndrome(v):
    return (v^(31 if v&16 else 0))&15
masks=[v for v in range(32) if v.bit_count()<=2]
n=f=0
for rows in product(masks,repeat=2):
    for v in range(32):
        i=next((k for k,x in enumerate(rows) if syndrome(v)==syndrome(x)),None)
        if i is not None and rows[i]!=v:
            f+=1
            i=None
        assert i==next((k for k,x in enumerate(rows) if v==x),None)
        n+=1
print("G82",n,f)
```
