# ROOT3591 — exact complexity of positive witness selection from compact generators

## Two exact external theorems (standard structure)

Use the actual canonical-reply fiber of G3574: a timely positive raw
formula has a single physical trace Z and one accepted pair (Z,a)
for every marked assignment a satisfying the historical raw Val.
An oracle providing sign and the physical trace does not determine
which a is supplied. These results concern *selection* rather than
search with a partially paid trace.

**A. Globally lexicographic choice.** Given a compact deterministic
generator p, input x, an explicit unary log-clock ell, and a binary
coordinate j, expand a legal raw CNF G in at most 2^ell steps
(with fixed polynomial simulation overhead), then wrap G in the
known-positive formula H below. Return bit j of the lexicographically
greatest actual unmarked width-exact assignment of H, ordered by
increasing variable number (equivalently read the corresponding bit
in the marked a). Treat an invalid generator or out-of-range index
by a deterministic default. This language is EXP^NP-complete under
polynomial time many-one reductions. In particular, a uniform EXP
indexed lexicographic reply selector exists iff EXP^NP=EXP.
Hardness holds even with a fixed generator for each reduction,
always satisfiable formulas, a known zero witness, and the entire
physical successful native trace easy to compute at the explicit
formula's scale. The trace can also be supplied by its recipe
to the compact algorithm at no additional asymptotic cost.

**B. Unique-fiber choice.** For every fixed deterministic compact
generator family F_x producing legal raw CNFs in time 2^poly(|x|),
with exactly one actual satisfying assignment on EVERY x, the
language of indexed assignment bits (x,j) lies in UEXP ∩ coUEXP.
Conversely every language L in UEXP ∩ coUEXP is a bit of the unique
Val assignment of one such family, with the coordinate fixed (0).
Consequently the property "every such fixed total unique-fiber
family admits deterministic EXP witness extraction (or equivalently
indexed bit access)" is exactly UEXP ∩ coUEXP=EXP. This is a
*family-local* total claim, not a characterization of a total
promise extension on arbitrary codes which may fail uniqueness.
No uniqueness test algorithm is implied.

A and B separate the requirements for selecting a particular
witness. A known trivial witness suffices for an unrestricted
choice on the family of A, but requiring a lexicographic witness
can impose a much stronger complexity barrier. A unique positive
fiber has zero choice entropy but can still encode an unambiguous
exponential computation; known SAT sign isn't a witness. This
refines ROOT3583 and R3581. Neither equality is asserted true
or to be a consensus assumption. Neither theorem implies ordinary
P versus NP independence or an arbitrary Herbrand-source lower
bound; a general winning source need not require a lexicographic
choice, and a model need not supply a lexicographic reply.
The primary classical analogue for A is Mark W. Krentel,
[The Complexity of Optimization Problems](https://doi.org/10.1016/0022-0000(88)90039-6),
JCSS 36(3), 490–509 (1988), in particular OptP/LEX completeness.
Our claim is the exact compact-scale complexity boundary inside
the prior canonical receipt interface, not novelty of LexMaxSAT
or the standard parsimonious Cook-Levin construction.

## Proof A

Input size m includes the explicit generator description, input,
unary log-clock, and binary index. Expanding the formula and
computing its width use 2^poly(m) time. Use ordinary SAT oracle
queries on explicit CNFs to construct the lex greatest assignment:
at each variable, choose 1 if a completion exists with that value
and the already chosen prefix; otherwise choose 0. There are only
exponentially many steps/queries, each exponentially bounded in
m. Thus the language belongs to EXP^NP.

For hardness let a fixed deterministic oracle machine M decide
L in EXP^NP within T=2^poly(|x|) time, using SAT as oracle (a
fixed polynomial-time reduction transforms any NP oracle).
Construct a deterministic explicit verifier expanding in
poly(T) time: its free variables include T chronological answer
bits b_0,...,b_(T-1), an output bit o, and sufficiently long
padded NP witnesses for every potential query. Simulate M with
the guessed answers (cache/repetition not necessary). Whenever
an answer bit is 1, check the corresponding query's supplied
satisfying assignment; a false answer is freely permitted.
Require o to equal the simulated result and unused answer slots
to be 0. Every fully true earlier prefix has a feasible
continuation: set a requested next bit to 1 if its SAT query is
true and supply an actual witness; then answer all remaining
queries 0. All-zero is always feasible. Every feasible true
answer is sound. The standard deterministic polynomial tableau
or circuit construction for this verifier yields a CNF G_x
in polynomial(T) time; Tseitin gate constraints ensure exactly
the intended accepting inputs extend; arrange the answer block
first, output bit next, then remaining witness/gate variables.
Include unused names by tautologies if needed. Unary historical
variable names cost at most another polynomial(T) factor.

A lexicographic maximizer of G_x must have the true oracle
transcript. Induct on answer index: previous correct bits fix
the current query; true answers in a feasible transcript are
sound; if this query is YES, a feasible continuation with bit 1
exists and defeats any otherwise-identical earlier prefix with
bit 0. Unused answer slots are forced 0. Thus o equals M^SAT(x).
This is precisely the kernel checked in Selection3591.lean
(best_correct and correct_unique). The construction is not
a truth-table expansion in the number of answers; it is one
polynomial-size verifier circuit in the explicit time T.

To make the known trivial positive witness (and fixed fast
physical trace) exact, shift G's variable numbers by one and
introduce selector z=0:

    H_G = (z ∨ ¬z) ∧ ∧_{C∈G}(¬z ∨ shift(C))
          ∧ ∧_{i=1}^{width(G)}(z ∨ ¬x_i).

z=0 gives the sole all-zero assignment; z=1 gives precisely
the old solutions, with z first in the lex ordering. G_x is
always satisfiable, so every greatest assignment chooses z=1;
then preserves the old lex ordering and o. The output index
in H is 1+T, representable in poly(|x|) bits. A native solver
recognizing the known-zero guard pattern in polynomial explicit
time can return YES on H (verify all-zero as a safeguard),
and use ordinary exhaustive SAT otherwise. This is a fixed
globally correct standard code; no claim it has global polynomial
runtime. All successful traces on the H image are ordinary paid
polynomial-size histories in the actual explicit raw length.
A compact algorithm can compute the whole trace in exponential
time, since the raw formula and the trace are both exponentially
bounded. The reduction computes only the fixed generator,
input and unary polynomial log-cap, output index; it does not
expand the exponential formula in the polynomial reduction.
Membership and hardness prove the stated equality criterion.

## Proof B

UEXP is nondeterministic exponential time with at most one
accepting computation on each input. For the fixed total unique
family, expansion and exact raw width calculation are deterministic
exponential time. Guess the actual assignment bit-by-bit at
that width and run deterministic Val; accept iff the chosen
coordinate is 1. The unique satisfying assignment gives at
most one accepting path. For the complement repeat, accepting
if the coordinate is 0, with deterministic defaults on invalid
indices. Therefore bit extraction lies in UEXP ∩ coUEXP.
If every such bit language is in EXP, output all bits including
the marker by exponential-time enumeration of exponentially
many addresses; the product of two exponential-polynomial
bounds is again exponential-polynomial. Conversely extraction
implies bit access.

For L ∈ UEXP ∩ coUEXP fix unambiguous exponential-time machines
M_1 accepting L and M_0 accepting the complement. Use one common
exponential time bound, binary branching encoding, and an
exact-length choice string. At each deterministic/nonbranching
step and after halt require unused choice bits to be zero
(or that unused padding is canonical). Thus there is exactly
one valid string per accepting computation. A deterministic
verifier checks the designated machine selected by z at the
first coordinate, with all witness/gate variables otherwise
canonical given that choice string. Exactly one of the two
machines has a unique accepting path, the other has none.
The signed verifier has precisely one pair (z,w). This
finite logical kernel is checked by signed_unique_pos/neg.
Use a deterministic Boolean circuit of size polynomial in
the explicit time bound, with fully defined gates and Tseitin
EQUIVALENCES (not merely forward implications), enforce
acceptance, and record all variables. Assignment extensions
for a fixed choice string are unique, because every gate is
determined in topological order. Emit the historical raw
CNF with z as variable 0; unary naming overhead remains
exponential. The generator is deterministic exponential-time
and F_x has unique Val assignment on every x, whose first
bit is precisely membership in L. This proves reverse
inclusion if all fixed unique families admit EXP extraction;
the direct inclusion EXP⊆UEXP∩coUEXP is deterministic simulation.
No generic P/NP collapse or global positive decision code is
required by B; actual canonical positive receipts at one standard
instance can carry this unique assignment whenever its true
terminal YES trace is available.

## Verification scope

Four clean Lean checks establish finite logical kernels;
native controls verify chronological selection, actual
Val encoding and fixed-physical-record behavior on small
instances. Complexity-class membership/hardness and the
size-controlled general circuit/Cook-Levin translation are
external standard mathematics, not claimed kernel-checked
from first principles in this module. This is a constraint
on possible refuter normal forms only, not unrestricted
classical D independence.

## C. Known multiplicity and independent components (exact weaker-collapse route)

The B classification extends beyond singleton fibers. Consider
any fixed total compact family with a nonempty positive Val
fiber S_x, where its exact count k(x) is deterministically
EXP-computable and k(x) ≤ 2^poly(|x|). The bit language of
the lexicographically greatest assignment is again in UEXP ∩
coUEXP. Guess the entire roster of k(x) actual width-exact
assignments in strictly increasing lexicographic order; check
all of them with the exact Val and check the order. The total
guess length and verification time are exponential-polynomial.
With the correct, independently computed count, any accepted
roster lists every solution once. Sorting makes that list
unique. Accept exactly when the chosen bit of its last entry
is 1 (for the complement, 0). There is exactly one valid
nondeterministic roster; the class bound follows. This does
not require computing the arbitrary #SAT count by guessing.
The exact-count assumption is crucial. Finite cardinality and
unique roster kernels exact_roster_complete and exact_roster_unique
are checked in Roster3591.lean.

More generally, if a generator's explicit CNF decomposes into
variable-disjoint components (free bits treated as singleton
components), and a deterministic EXP algorithm gives the exact
positive local solution counts, each at most 2^poly(|x|), the
same class bound holds even when the product of local counts
is DOUBLE-exponential in compact input length. There are only
exponentially many components in the expanded CNF. Enumerate
their canonical sorted rosters in a fixed deterministic
component ordering: the total product of the number of
components, local roster length and local assignment width
is still singly exponential-polynomial. All guessed local
lists are individually unique. Choose each component's greatest
assignment under the inherited global variable order, then
interleave. If a distinct global assignment improved the first
differing variable, in that component it would improve the
first differing local variable, impossible. This is
local_max_is_global in Lean. This yields deterministic
EXP extraction under UEXP ∩ coUEXP=EXP for a structured
known-count family of substantially higher witness entropy.
R3589 pursues different, unknown-count, component/mask
selection under EXP=NEXP. The comparable extra assumptions
must remain explicit, and none is asserted to hold in all
SAT inputs or arbitrary proof sources.

Seven finite Lean checks across Selection3591 and Roster3591
were run clean (four axiom-free, three relying only on
standard Lean axioms). Actual native controls: 32 adaptive
transcripts, 65,536 Val evaluations, 16 unique positive
families, and 128 packed Q checks; full physical traces on
fixture cases were identical within each positive fiber.
