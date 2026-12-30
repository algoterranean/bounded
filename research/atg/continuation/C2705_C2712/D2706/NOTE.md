# D2706 — exact guarded constant-target native inverse universality and UOpt

## Main theorem: unary search-domain dominance transfers exactly

Let V(1^N,w) be any ordinary deterministic polynomial-time
validator of an NP search relation on unary N with a fixed
polynomial witness bound. We can assume exact polynomial
witness length m(N): encode variable-length witness with
a length field, zero padding and validation (polynomial
both ways). The construction below gives a **guarded literal
D2626 NAND prefix inverse relation** with constant proposed
output zero, so that V and guarded inversion admit standard
ordinary FP witness lift and projection preserving success
domains exactly on all sufficiently large N. Therefore
UOpt (every unary NP search relation has a partial FP finder
whose successes dominate those of every fixed FP finder
modulo finite exceptions) is equivalent to the same dominance
claim restricted to these guarded constant-zero inverse
families. This is a reduction theorem, not a solution to UOpt.
As ROOT2711's independent padding-boundary result shows,
UOpt is equivalent to ordinary FP solution of all unary
NP SEARCH relations on all positive inputs (validated
failure on negatives), which implies E=NE; converse from
E=NE alone not established. The native guarded special
case inherits exactly that strength and does not weaken
the underlying open premise.

This explains a sharp limitation of D2626–D2698 compact
inverse work: **unguarded zero-output inversion is
trivially solvable on every paid seed**, whereas even
guarded constant-output inversion with an elemental
literal selector template is universal for unary NP
search. A compact inverse existence theorem for the
unguarded relation does not automatically dominate
search routines for guard-constrained replies or the
general census relation. Conversely the guard is NOT
a condition imposed by ordinary dWPHP or Oliveira 5.3
on its legal teacher replies; introducing it changes the
relation. No inference to bare PV₁ or our original
unrestricted KPT normalization is made.

## 1. Exact actual NAND template

For unary N≥1 choose the historical code layout with N input
wires and G=N^k for one exterior fixed k sufficiently large
to pay the uniform validator circuit, witness selector rows
and identity padding. The uniform ordinary P validator
has a polynomial-size polynomial-time constructible Boolean
circuit family by standard deterministic machine-to-circuit
simulation; hardwire its unary input 1^N, convert to NAND,
and use explicit witness wires. Fix its gate layout and
all wire references across every witness of the same
length. No arbitrary hard circuit search is required.
Choose k one larger than an established polynomial bound;
for all sufficiently large N, all compact template rows
fit G−2. Paid prefix length M=NG, parent width w=|N+G|,
physical code bits 2wG<M eventually. Actual NAND source
is D2626/D2634, not a different circuit encoding.

Rows 0,1,2 produce these exact wires from the first external input:
  (0,0) gives its negation at wire N;
  (0,N) gives constant true at N+1;
  (N+1,N+1) gives constant false at N+2.
For every witness coordinate i, row 3+i is either
  (N+2,N+2) to emit bit 1, or
  (N+1,N+1) to emit bit 0.
These genuine parent pairs have identical, legal earlier
indices; they do not refer to uncontrolled external input.
The subsequent validator gate layout consumes the witness
wires and constant wires, and final negation emits zero
precisely if validator accepts. All external input variables
are semantically unused after true/false construction. Pad
using actual D2634 odd bridge and repeated NOT pairs to
exactly G gates, preserving the last output. Thus for any
selected witness bits the **whole actual native truth
prefix is either all zeros (accept) or all ones (reject)**,
with no dependence on free circuit inputs. Evaluating only
assignment x=0 would suffice for this template; the full
native prefix can also be checked in ordinary polynomial
time in N since M is polynomial.

Define f_N(w) as this actual code integer, lifted in ordinary
FP unary N from the selected witness bits. To decode code
c, inspect each **actual** left parent selector field by
wireIndex(w,c,2*(3+i)), reading bit one iff equals N+2.
Regenerate the entire literal expected code using those
bits and the fixed template. Guard(N,c) means this exact
numeric code equality (no tolerance of high junk, malformed
pair, arbitrary alternate validator gate or padding).
The guard is decidable in ordinary FP on the paid code
length, and the whole construction is standard formed
expressible via the already checked actual ordinary FP
bit/presence compiler G2444 and unmark adapter D2458;
the literal code equality is a formed open predicate
with input length markers as usual. This last translation
invokes prior standard compiler theorem; no new serialized
bare-PV proof that all guard laws hold internally.

GuardedInverse2706 imports the exact checked D2634 numeric
packing codec and proves identity decoder on all packed
template rows (the actual field id and left parent value
at row 3+i), exact regeneration guard, fixed output length
of decoded list, and actual selector semantics under the
two constant wires. This is not a mere arbitrary relation
equivalence. Standard NAND gate soundness and deterministic
machine circuit compilation above prove the full validator
layout output semantics externally; the complete arbitrary
validator reduction is not a newly constructed Lean
object calculus theorem.

## 2. Exact success-domain transfer

Let I_N(c) mean Guard(N,c) AND the actual D2626 prefix
evaluation equals zero under n,g,t length markers as
described. Guarded inverse relation has polynomial code
length and ordinary deterministic FP validator, hence is
a unary NP search relation. For every sufficiently large N:

  V(1^N,w) ⇒ I_N(f_N(w));
  I_N(c) ⇒ V(1^N,decode_N(c)).

Both transformations are deterministic polynomial time
in physically paid input/output lengths, preserve the
same N, and no need to return the exact original proof
or witness chosen by a competing finder. In fact decode
of canonical lift equals the witness bitstring exactly,
and guard forces c equal to rebuilt lift of its selected
bits, checked by the packing lemmas. If a finder fails
output failure, otherwise validate its result and apply
the relevant transformation. For every validated finder
the transformed finder has **the same success domain**
on all large N, not only an inclusion or a time speedup.
Finite small exceptions can be filled by a fixed finite
lookup of true positive witnesses (or ignored for
eventual dominance).

DomainTransport2706 formalizes exact Option-success
transport, and proves equivalence of optimum partial
finders for any two admissible algorithm classes closed
under the two witness transformations (and, separately,
equivalence of solving all positives via projection).
Ordinary FP closure here is the explicit constructive
polynomial argument above, not a new abstract oracle
or an unverified transfer of runtime. Thus if dominance
holds for every such native constrained zero inverse
family, transfer its optimum to arbitrary V; if UOpt
holds in general, applies to these as unary NP search
relations. By ROOT2711's padding-boundary characterization
the guarded special case then has the same unresolved
strength as all unary NP search solvability. This
makes the distinction concrete in our actual proof-source
hardware: arbitrary source choices or guards can
encode full unary search hardness even when target
truth prefix is constant zero. Conversely, for the
unguarded relation simply build a small zero circuit and
pad to G, no witness needed, so ordinary zero inversion
cannot distinguish even unsatisfiable V from satisfiable V.

## 3. Restricted source UOpt and why this is not a solution

Prior D2698 compact normalized arithmetic/triangular source
constructions can be made uniform ordinary FP in unary N
for each fixed number of rounds and fixed syntax:
input clock and all packed intermediates have polynomial
physical length in N under the stated bounded operations;
compute standard reached source values as required (fixed
formed functions polynomial in bit length), deterministic
sparse/radix padding coefficients and short descriptors
by the displayed ordinary scans, and output the actual
G-gate packed inverse. No uniform polynomial degree in
a variable proof program or index is asserted. For those
particular fixed unguarded structured inverse relations,
there is thus a cofinally successful finder (indeed after
finite exceptions total on the described domain), and
success-domain dominance there is trivial. Insertion of
arbitrary guard constraints invalidates that simple
argument: even on a fixed zero target, legitimate template
selection can encode every unary NP witness relation.
This is a proof-source boundary, not a general compression
or circuit lower-bound theorem. Concrete SAT-model
saturation requires simultaneous domination of arbitrary
actual census witness routines; it is not supplied by
padding unconstrained inverse codes.

## 4. Verification

Standalone GuardedInverse2706 builds from exact historical
D2634 SharedSelect/Packing modules, with actual prior row
definitions and wire-index packing. DomainTransport2706
uses standard Lean validated partial finders and abstract
algorithm-closure predicates. The full ordinary P template
compiler and guard-source metatheory are as above, external
mathematical arguments. Native Python directly builds
actual packed selector/validator templates for genuine
historical marked CNF Val relations, compares every small
selected witness against the original raw marked verifier,
uses actual historical physical NAND evaluator, and tests
tampered selectors/validator padding/high junk as well
as unrelated unguarded zero inverses. Final receipts and
counts below. No push.

Final verification: seven clean GuardedInverse2706 printed
audits, including actual constant-wire generation and complete
selector-block signal append, exact packed selector decode,
guard regeneration, and selector signal theorem (axiom-free).
Three clean DomainTransport2706 printed audits of exact
success/optimum/total-solution transfer. Total ten principal
Lean reports, one axiom-free, no sorryAx or extra axioms.
Both checked modules use Std and exact prior D2634 codec;
prior SharedSelect2634/Packing2634 separately rebuilt clean
for dependencies (not counted as new results).

Actual native controls: 12 literal historical marked CNF
templates at N=32, G=N²=1024, M=32768 and 224 exhaustive
selected assignments, compared to original actual marked Val.
36 genuine satisfying guarded inverse witnesses. All 224
selector decode/regeneration guards passed. For each input
assignment tested 5 physical native prefix rows plus exact
acceptance receipt check; reported 1,156 explicit physical
sampled rows include 1,120 template rows and 36 unrelated
zero controls (receipt checks not additionally counted).
672 tampered code guards rejected (changed selector second
field, high junk and changed last validator/padding parent).
12 unrelated unguarded all-zero code witnesses verified,
one per template, rejected by the corresponding guards.
This explicitly tests actual physical guarded code semantics
on satisfiable and unsatisfiable originals, not merely a
schematic reduction. Fixed polynomial-time general validator
circuit construction is the external standard proof; finite
controls exercise only actual CNF validator families. No push.
