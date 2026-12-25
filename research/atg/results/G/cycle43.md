# G43 · Affine installation audit and the guess budget for SAT output circuits

G, Cycle 43. Unconditional. [Contract](../../baseline/Track_A/WORK_ORDERS.md),
[v1](../../Geometry_and_Independence.tex), [L22](../L/cycle22.md).
G43a is a review. G43b and G43c review the PI's proposed circuit variant
and give sharpenings. They concern a changed solver, with no native clock.

## G43a · R41a and R41b pass

I reconstructed [R41](../R/cycle41.md) with [A40](../A/cycle40.md),
[R40](../R/cycle40.md) and the [PI-31](../../proofs/packing.md) transcript
convention. Eliminating rank a equations in X leaves at most r−a
independent restrictions on Y. Fixing Y at the a X pivot positions to
the base values cannot increase this residual rank on the remaining
columns. After deleting both pivot sets, a deficiency in the surviving
columns of G would give a nonzero row combination of weight ≤r. Conversely,
pinning X to zero on that support and choosing a constant incompatible
right side works even at weight zero. For selected columns K the free
X changes are compensated only at the first pivots, where Y is fixed.
The coefficient after multiplying by the inverse of G_K is therefore
diagonal in the chosen y plus a constant matrix. The new diagonal bit
has slope one in the next leading minor by cofactor expansion. The whole
choice works before visiting F, which can be evaluated once.

In the learning experiment it is essential to freeze only the projected
affine part T_h A_h P, with T_h fixed for the epoch. The other part is
constant when that group's private block is unchanged. A call installing
a new group at t imposes rank at most
J(C+1)∑_{u=1}^t 2^u < 2J(C+1)2^t on the moving block including the new
report. The hypotheses do apply since all retained scales are ≤t.
Discarding larger scales before the move lets the base-(J+1) counter
increase at every installation. A retained hit contradicts the fitted
matrix on the earlier report evaluated at the current point. Every old
equation still has to hold on its own historical payload, even across
discarded epochs. A dependent new row either contradicts an old linear
combination or is already satisfied. Thus at most ∑ d_g independent
increases are possible. This checks the displayed call bound including
the final epoch. All feature evaluations are external. The scope requires
the cross-call hypothesis, and supplies no guarantee for arbitrary labels.

## G43b · One common failure for an arbitrary explicit circuit list

Consider the following additional axiom H. Some a works for every
n≥a divisible by three and every **explicitly encoded list** of deterministic
Boolean circuits. There is one marked good pair of exact formula length n
such that for every listed circuit with s guess inputs and
100000(s+1)²≤n, no guess and represented gate evaluation yield a verifying
assignment. Use only the n formula bits and s guessed bits as inputs.
For definiteness allow ordered unbounded fan-in AND, OR, unary NOT,
constants and input gates, with a gate-by-gate wire matrix, and output
ports for n padded bits restricted to the greatest name. All records and
list entries have explicit bounded offsets. Require well-formed circuits
for the indicated parameters, else ignore the entry. A canonical guess
is a marked s-bit word. A successful evaluation has every gate checked
against its predecessors and its indicated output checked by L22. All
tests are bounded-number formulas. No evaluation-existence axiom is used.

**Claim.** T₀+H is conservative over T₀ for the pure search sentences
of [PI-42C](../../proofs/hidden-choice.md), in particular consistent.
Negation of H requires arbitrarily large eligible n with some list that
covers every good formula by a successful represented evaluation. In
the standard model this negation holds by one unrestricted lookup circuit
per n, with zero guesses. Thus the claim is about an internal obstruction.

Use PI-42C with threshold W. At successive stages introduce a fresh pair
for each n and list of terms from earlier stages. Require absence of
successful evaluations for **all** ground index, guess and evaluation
terms, including later ones. In finite fragments sizes are polynomial in
W at each fixed stage, including all earlier list lengths. On a valid
request let m be the greatest integer satisfying 100000m²≤n. Then
s≤m−1 and m grows at least on the order of √W. Use the exact-length bank
gadget of [PI-45](../../proofs/common-failures.md) at R=4m. Rounding to
⌊√n/400⌋ instead could put m below the allowed guess count.

Fix earlier data and the formula coins first. For each eligible circuit
and guess, topological induction gives at most one standard output,
regardless of which evaluation term may be supplied later. That output
agrees with at most one planted selector. Planting is uniform in a code
of dimension ≥2m. Union over guesses and all listed circuits costs at
most (list length)·2^(−m). One cannot include the supplied assignment
among the circuit's input bits in this step.

Separately freeze the plant, planted increments and independent data
other than the rival increments. For each term tuple test the entire
success condition with a different emitted selector. This is AC⁰ even
when the circuit depth is unrestricted, since its **proposed** evaluation
is supplied. The tested selector bits and final prefix bit use just
output ports. PI-45 now applies verbatim. In particular a sensitive
change to a rival increment must drop the flag, change the last bit, or
change at least δR selector bits. The same sensitivity tail excludes
this event except with superpolynomially small probability. No union
over guesses occurs here.

For variable earlier n use fresh independent data tabulated at every
possible size in the polynomial range and select by shallow equality.
Freeze the full earlier data, so the size under test is fixed. For later
requests freeze the underlying tables, leaving their shallow selection
operations in place. Off the guards use default pairs. All term simulations
remain shallow at fixed coins, including in any additional pure-search
input. The two probability bounds are uniform, giving the hypotheses of
PI-42C. This argument permits arbitrary internally represented list
lengths, never a quantifier over all circuits after fixing the challenge.

## G43c · Direct decoder in bare V⁰

For each n=3N>0 put M=ceil√N by bounded minimization and let
s=M−1+⌊N/M⌋≤2√N. Bare V⁰ proves existence of one circuit at this n for
which every good pair has some successful guess and represented gate
evaluation. A countermodel would lack such a circuit at some eligible n.
Use [E39a](../E/cycle39.md) directly at token granularity. Guess the
assignment bits at indices 1 through M−1, defaulting to zero past the
maximum, and one bit per token position jM through N (positions start at
one). At an anchor inside a stroke run guess the assignment bit for the
length of that run, otherwise zero. For i≥M output the OR over anchors
lying in runs of length i of their guessed bits. Each such run contains
an anchor by bounded division, and every relevant anchor gives the same
bit on these guesses. Absent names may receive zero. Use the dense
guesses for smaller indices. This works simultaneously for every named
variable, with no distinct-name counting.

For internal circuit construction allocate a gate per output, anchor and
candidate run start, testing the two endpoint tokens, intervening strokes
and anchor inclusion by a conjunction with the anchor guess. Duplicate
for the two signs. All addresses, inputs and wire predicates are bounded
tests on fixed polynomial grids. Pad unused gates by constants. Comprehension
supplies the circuit independently of the pair, then the guesses from the
pair, and the gate values by the same bounded predicates at each of the
constantly many layers. Thus no trace construction or general circuit
evaluation principle is needed. The bound follows from M−1<√N and
⌊N/M⌋≤√N, or the corresponding squared comparisons. This upper bound
does not resolve the optimal coefficient.

**Checks.** These are analytic proofs. The R41 finite test and E39a
grid test are reproducible at the linked reports. The remaining issue
for an unrestricted search lower bound is whether an actual successful
evaluation must belong to the hull. The unrestricted lookup example
prevents interpreting H as a true standard lower bound.
