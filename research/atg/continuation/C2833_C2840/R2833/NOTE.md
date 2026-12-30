# R2833 — semantic rank-one projected witnesses do not yield feasible affine envelopes

No BRCP, paid markers, new hull or alternate target. This is a
cryptographic and computational barrier to removing the explicit
compact affine-source compiler condition in R2825's direct
ordinary proof-source theorem. Uses ordinary generic randomized-
secure one-way functions, NOT a one-way permutation or
exponential hardness. No claim of unrestricted PNP independence.

## 1. Exact hard envelope search on actual raw formulas

Assume a uniform polynomial-time one-way function f secure
against ordinary randomized polynomial-time inversion: with
uniform n-bit seed X and y=f(X), every PPT algorithm has
negligible probability of producing x with f(x)=y (at the
appropriate seed length). Output length may be polynomial,
not necessarily preserving length or injective.

Define the generic affine-envelope task relevant to R2825:
input an actual marked raw CNF F, its deterministic canonical
positive-pair-graph maximal matching endpoint cover B, fixed
partition B=B_2∪B_3 (either block may be empty), and an explicit
compact Boolean circuit C outputting a candidate original-width
assignment vector; projected images are interpreted over F2
and F3 respectively. PROMISE each projected semantic image has
affine dimension at most one. Required output is an explicit affine
envelope for each projection (offset and basis or equivalent
explicit linear representation), covering all actual outputs of
C on all Boolean inputs; dimensions ≤K log(L+2) where L is
literal instance/CNF/circuit size and K fixed. The algorithm
may overapproximate; it need not return the exact affine hull,
compute rank, provide a membership proof or find a valid
witness itself. Assume it runs in polynomial time on all
inputs and succeeds on promised inputs (or PPT with fixed
inverse-polynomial success). Off-promise no correctness claim,
but outputs must be time/size bounded; invalid shape or excess
rank may be discarded. This is stronger negative result than
NP-hardness of exact rank: even a SAFE very small overapprox
on promised rank-one input is cryptographically hard.

**Theorem.** Under the above standard OWF assumption there is
no such generic algorithm. Same for any single fixed prime
and full B block. In mixed case enumerate actual coefficient
ranges 2^r2 3^r3 as R2825; they are polynomial in literal L
if both dimensions O(log L). Thus the claim rules out replacing
a genuinely effective explicit/proof-bearing affine envelope
in the source transformation by an efficient generic procedure
on merely semantically low-rank projected circuits. It does
not rule out R2825's compact syntactic affine compiler, nor
source-specific algorithms using more proof-context structure.

## 2. Ordinary isolation, no permutation assumption

On input y=f(X), let S={x∈{0,1}^n : f(x)=y}, nonempty.
Choose k uniformly from {1,...,n+1} and random affine hash
h(x)=A x+b over F2 with k-bit output (A random k×n, b
random k-bit offset). For any two distinct x,x', (h(x),h(x'))
is uniform on ordered pairs: each row's dot product with
x−x' is uniform and independent of offset-adjusted h(x).
Thus h(x)=0 indicators pairwise independent.

There exists one k in this range with μ=|S|/2^k in [1/4,1/2].
Let Z count elements of S hashing to zero. Then E[Z]=μ and
E[Z(Z−1)]≤μ² by pairwise independence. Pointwise for every
nonnegative integer Z:

    Z ≤ 1_{Z=1}+Z(Z−1).

Hence Pr[Z=1]≥μ−μ²≥3/16 at the good k, and over random
k success ≥3/(16(n+1)). This holds for each nonempty
preimage set, with no distributional smoothness premise.
This is ordinary Valiant–Vazirani isolation
[primary TCS 1986 paper](https://doi.org/10.1016/0304-3975(86)90135-0),
in simple affine-pairwise-independent form; no novelty
claim for the hashing/isolation lemma.

## 3. Actual raw proof-source circuit and canonical projection

Build ordinary polynomial-size Boolean circuit for
f_n(x)=y and h(x)=0. Standard acyclic Tseitin CNF has one
valid complete gate assignment per satisfying seed x, since
each definition fixes output from inputs; output conditions
are unit clauses. Use actual historical raw CNF encoding,
charging unary variable names. Size polynomial in n including
all literal indices, circuit gates and hash coefficients.
Add one forced true flag and if necessary a forced fixed
dummy so total variable width N even. Add a literal tautological
clause containing ALL positive variables and the negative of
the flag. This imposes no extra truth constraint (flag or
its negation occurs), but positive-pair graph becomes complete
on N distinct variables. Its deterministic maximal matching
endpoint cover B from R2825 necessarily covers every variable
because N is even; split B into two FP chosen blocks.
Zero vector is not a verifying assignment due forced flag.
No hidden variable elimination or semantic equivalence affects
the actual literal B.

Define actual polynomial-size Boolean circuit C(x) that
evaluates the entire deterministic complete gate assignment
vector w(x), tests f(x)=y and h(x)=0, and outputs w(x) if
valid or the all-zero width-N vector otherwise. This circuit
and F are constructed from actual y/hash without knowing
any inverse. If the hash isolates exactly one x*, semantic
range is exactly {0,w*} (for nontrivial domain and true flag);
each projected field image is contained in the line through
0 and its actual projection of w*. Thus rank≤1 over BOTH
F2 and F3, irrespective of how B is partitioned. Even for
one empty block rank0 fine. This is genuine compact nonlinear
source syntax giving low semantic affine dimension, not a
given affine factorization or explicit unknown basis. It
could be used as an ordinary later-witness candidate function;
we do NOT claim it arises essentially in any hypothetical
winning extracted PV proof.

Run alleged envelope algorithm on this actual F,C. Check
returned shape/coordinate order and rank and cap output
size; normalize basis by ordinary Gaussian elimination over
the fixed indicated fields. Enumerate 2^r2·3^r3 coefficient
tuples (polynomial in literal L), form Boolean block assignments
discarding any nonboolean values, and merge original full
width. Here B covers ALL variables, so no Horn-completion
assumption is even needed; check each candidate with actual
RawParser.verify. On isolated promise instance a safe envelope
contains w*, so some accepted actual assignment exists and its
seed bits are an inverse of y. Off promise the algorithm
may return arbitrary envelopes, time/size guards and actual
Val verification ensure no incorrect inversion output accepted.
If envelope output itself randomized, promised success
multiplies isolation probability; still nonnegligible.
For every y from the image, promised isolation succeeds with
inverse-polynomial probability, hence this is a PPT inverter
contrary to OWF. The result holds even if procedure may use
a free stage-length metadata field or all fixed first-context
constants: those fields can be fixed standard values in
this task. No claim about a solver allowed an NP oracle or
arbitrary nonuniform uncharged advice.

## 4. Exact semantic affine rank: complexity and limits

For ordinary Boolean circuit C, testing whether its affine
range over a fixed finite prime field has dimension ≤k is
in coNP: if rank>k, exhibit k+2 input words whose output
vectors are affinely independent and check by Gaussian
elimination in polynomial time (ignore k above output width).
It is coNP-hard even k=0, and for each fixed k: given Boolean
formula φ(x), circuit C(x,z) outputs z if φ(x) and zero
otherwise, where z has k+1 bits. If φ unsat, image {0};
if sat, image all Boolean vectors of width k+1, spans full
affine dimension k+1 over either field. For variable output
width this is also a sharp rank-gap obstruction to exact/
approximately numerical rank classification. The rank-one
promise extraction theorem above is stronger in another
sense: even returning a safe dimension-O(log L) envelope
rather than reporting exact rank fails under OWF (a fixed
arbitrary rank-one guess cannot cover the hidden actual
one-bit direction).

Conversely with an NP oracle the exact affine hull of ANY
compact Boolean circuit output range over a fixed prime
can be produced in polynomial time with that oracle. Start
with c=C(0), empty column span. Ask whether some x has
C(x)-c outside the currently accumulated span, an NP
existential test with actual field Gaussian rank check.
If yes find such x by standard NP self-reduction, append
its vector; rank strictly increases, at most output width
iterations. If no, current affine hull covers all range.
Thus P=NP would give a generic FP envelope algorithm,
and under OWFs the rank-one decision/envelope restrictions
cannot provide that missing efficient actual normalization.
This precisely quantifies the missing *computational extraction
of explicit geometry*, not merely existence of low-dimensional
semantic structure.

## 5. Relationship to direct ordinary proof source

R2825's actual compact projected affine compiler assumes
known field coefficients/actual linear DAG or a proof-bearing
equivalent compact map, then linear algebra genuinely reduces
first-context Horn deletion assignment enumeration. R2833
shows semantic affine rank ≤1 of an arbitrary compact
nonlinear projected witness circuit is insufficient to
obtain such an effective explicit map under familiar OWFs.
The restriction is not a numerical rank lower bound on
actual proof-derived essential repeats. A proof-specific
normalizer might exploit actual proof syntax, or make a
different candidate machine requiring none of these envelopes;
our reduction does not exclude that. A standard OWF does not
by itself show ordinary P≠NP is unprovable in PV₁ here.
This is a crisp obstacle to a proposed normalization direction
and a meaningful computation-vs-affine-representation connection;
classical isolation and generic rank computation are prior
methods, no general novelty claim without literature comparison.

## 6. Verification scope

RankBarrier2833.lean: seven clean prints, ordinary axioms
only, no sorryAx. Checks pointwise and summed singleton/pair
incidence bound underlying isolation, exact two-output line
membership over any modulus ≥2 for Boolean vector, gated
rank-gap range core, and actual historical RawParser.verify
menu selection soundness/completeness. Probability/OWF reduction
and ordinary general Tseitin generation are external.
isolate_rank.py: actual finite raw Tseitin gate definitions
and original native raw verifier; 4,096 raw checks on a toy
noninjective f with random affine hashes, 52 isolated two-
point fixtures and 312 exact mixed-field rank checks. Exhaustive
18 pairwise-hash pair independence checks, 25 finite isolation
probability checks. Controls are not OWF security evidence or
a Lean proof of cryptographic hardness. No push.
