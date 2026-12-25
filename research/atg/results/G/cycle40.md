# G40 · Common ternary challenges and a limit of character separation

G, revision 1, proposed proofs for independent review by X or PI. The
[contract](../../baseline/Track_A/WORK_ORDERS.md) and
[v1](../../Geometry_and_Independence.tex) apply. These are external
combinatorial results, unconditional. No direction of independence is inferred.

## G40a · Local switches and bounded choice

Replace the parity recurrence in [PI-45](../../proofs/common-failures.md) by
addition of trits as in [X36b](../X/cycle36.md). Use the **same** prefix
register on both branches. Fix the planted selector σ in a binary linear
code D and the planted increments. Let x_i be the hidden increment minus
the planted one, independently uniform modulo three. For any emitted
selector z, the *binary* difference c=z XOR σ belongs to D. The difference
of the two last registers is precisely the **ternary** sum c·x. One does
not need to compute the complement of the adaptive selector by a modular
gate. It is already given by the two selectors.

For even R, if D allows all switches on disjoint consecutive pairs, a
constant-depth circuit flips the first pair with x_i+x_(i+1)=0. It changes
only the prefix at the first coordinate of that pair, by adding x_i. This
gives another satisfying assignment with probability 1−(2/3)^(R/2).
This is a counterexample to a proposed bound on recovering *another*
assignment without code distance. It does not construct a successful table
and trace. A code of distance δR rules out all changes of fewer than δR
positions. Moreover any total D-valued selector for which every individual
input change affects fewer than δR outputs is constant by connectivity.
This last assertion requires valid code outputs everywhere.

For any fixed size exponent, depth and polynomial list of candidate c≠0
fixed **independently of x**, flagged AC⁰[2] success restricted to that
list is R^−ω(1) at linear distance. Indeed, intersect the exact success
test with equality to each c and subtract the planted final register.
Freeze the coordinates outside its support. X36b gives the bound for the
resulting certification on at least δR independent trits, uniformly in the
frozen data. Take the polynomial union. The list may depend on the plant
and all other fixed data. A falsifier would give an inverse-polynomial
success subsequence at fixed budgets on such lists. This leaves unrestricted
selection open.

## G40b · An exponential obstruction for a common character span

In X36b the annihilating function is supported on a large set U of
character indices. Multiplication by a degree-d approximation keeps its
Fourier support inside U+B_d, where B_d is the ternary Hamming ball
around zero. Multiplication by a fixed character with index c puts it in
U+c. Test the proposed strengthening that one can arrange disjointness for
every nonzero valid c at once. Even this prerequisite for that particular
argument fails at high rate.

**Statement.** There exist δ>0 and for all sufficiently large R=30r
binary linear codes D of dimension at least 29r and distance at least δR
with r checks of weight at most 90, for which the following holds for every
integer d≥0. Regard the bits of each codeword as ternary digits. If

    (U+c) ∩ (U+B_d) = ∅   for all 0≠c∈D,    U ⊆ (Z/3)^R,

then, with α=√3/2^0.9 < 1,

    |U|/3^R ≤ (1 + α^(−R)/|D|) α^(d+1) / √(1−α^(2d+2)).

Thus at d=ω(log R) the common span has superpolynomially small relative
dimension. The negation would give, for each δ>0 and arbitrarily large r,
a violating d and U for every code with these parameters, or no such code.
This is a counterexample to sufficiency of distance and sparse checks for
this support argument. It does not preclude other codes or an argument
using relations between different selector fibers.

**Construction.** Form an r by R binary matrix H from thirty independent
r by r blocks, each a sum modulo two of three independent uniform
permutation matrices. Partition the blocks into ten groups of three.
For any nonempty proper support of size t on the rows, the chance its
indicator kills one block on the left is at most 1/binom(r,t), by exposing
two permutations and prescribing the third image. The full support never
kills a block. Hence the probability any of the ten groups lacks full row
rank is at most 10 times the sum of binom(r,t)^−2 for 1≤t<r, which tends
to zero.

For a support of t columns in the kernel, the 3t incidences occupy at most
l=⌊3t/2⌋ rows. For each permutation, sampling without replacement bounds
the probability all its chosen images land in a prescribed l-set by
(l/r) to the number chosen. Independence across permutations gives the
union bound

    binom(R,t) binom(r,l) (l/r)^(3t) ≤ (C√(t/R))^t

for t≤δR and small fixed δ, by binom(a,b)≤(ea/b)^b and increasing l to
3t/2 in this estimate. Take C√δ<1/2 and split at √R as in PI-45. Thus
both properties hold simultaneously. Fix D=ker H. For any w-set S the
space of dual words supported on S has dimension at most w/10. Indeed
projection onto **each** group is injective on the dual and some group
meets S in at most w/10 places.

**Shift estimate.** Use the complex cube root ω here only for counting
indices, independently of the field used for circuit approximation. For a
ternary v of weight w, expand each factor ω^(v_i c_i) as the sum of its
constant and binary sign terms on c_i. Their coefficient magnitudes on the
support are 1/2 and √3/2. Averaging over D kills all sign terms except
those indexed by dual words. Consequently

    |E_{c∈D} ω^(v·c)| ≤ 2^(w/10) (√3/2)^w = α^w.

**A polynomial filter.** For q=α² define real polynomials M_j(w) by

    ∑_{j≥0} M_j(w) t^j = (1−t/q)^w / (1−t)^(w+1).

The coefficient has degree at most j in w by binomial expansion, and
M_j(0)=1. Multiply two generating functions with variables s,t and sum
over integer w≥0 with weights (1−q)q^w. The geometric sum equals
1/(1−st/q) for small s,t. Thus the M_j are orthogonal with squared norms
q^−j. The degree-d polynomial

    P(w) = (1−q) ∑_{j=0}^d q^j M_j(w) / (1−q^(d+1))

has P(0)=1 and squared norm (1−q)/(1−q^(d+1)). Removing the term at zero
shows for every w≥1 that α^w |P(w)| ≤ α^(d+1)/√(1−α^(2d+2)) = ε.

**Counting overlaps.** On ternary functions let A_i average over the
i-th coordinate, L=∑_i(I−A_i). The character of index v has L-eigenvalue
wt(v). The operator P(L) uses only translations in B_d, since each factor
changes at most one coordinate. Write f=1_U and μ=|U|/3^R. The normalized
inner product of f with P(L)f translated by any nonzero c∈D is zero by
disjointness. Average over D excluding zero and normalize by |D|. By
the shift estimate, every nonconstant eigenvalue of this averaged
translation followed by P(L) has magnitude at most

    (α^w + 1/|D|) |P(w)| ≤ (1+α^(−R)/|D|) ε = η.

The prefactor tends to one exponentially since |D|≥2^(29R/30). The
characters form an orthonormal basis by summing a geometric series at
each coordinate. Thus 0≥(1−1/|D|)μ²−η(μ−μ²). For d below the minimum
distance, ε≥α^R>1/|D|, giving μ≤η. For larger d a nonzero c belongs to
B_d and disjointness forces U empty. This proves the bound.

**Scope and costs.** Independent sign choices and code checks of fixed
width use O(R) variables and occurrences, hence O(R²) raw bits with
v1 unary indices. Even the large width can use a constant truth table.
The code is fixed externally for the bank. With R a suitable constant
multiple of m its planting probability against all codes of length ≤m
is at most 2^(m+1)/|D|. No schedules, new tapes, preprocessing, verifier
changes or altered inclusive clock enter a native program. G40b addresses
the size of the common support only. Even if disjointness held, replacing
a fixed character by a pointwise selected one would require controlling
the selector indicators. The next test is whether this control follows
for selector maps with a small number of globally varying bits and many
locally dependent bits under a *partial* success flag. All derivations
above are analytic. The inherited serialization control is
<code>python3 -B experiments/choice36.py</code> from atg and does not
test the new estimates.
