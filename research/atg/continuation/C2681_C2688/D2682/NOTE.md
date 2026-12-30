# D2682 — synchronized multiple padded reply tracks and marked finite-state composition

## New proof-source theorem (actual fixed finite-state compositions)

Use D2626/D2674 paid literal NAND prefix convention: N power of
two, fixed k≥1, G=N^k, M=NG, ell=log₂ M, parent field width
w=|N+G|. A fixed finite number of previous replies c_1,...,c_r
are the **actual code integers** of G-gate padded compact
poly(ell)-gate circuits. Pad each using the same D2634 rule;
let h be the maximum compact/odd-bridge row count, so every code
has the same literal high regular tail from row h to G−1.
Read the aligned physical width H=2wG bits of all these codes
as synchronized r-bit symbols, from high to low unless specified.
All differences reside in the low P=2wh=poly(ell) bits. On a
regular field, the symbol at each bit position is either the
all-zero or all-one tuple, because every track has exactly the
same padded parent value. It is not the case that the code
integers must agree in the irregular prefix, nor that their
underlying truth tables must agree.

**Theorem.** For any fixed finite acyclic composition of finite
state, deterministic, letter-to-letter transducers over these
aligned tracks, allowing scans in either direction (each may read
multiple already computed tracks), every output track has a
polynomial(ell)-gate genuine NAND bit-address circuit, hence
a G-gate exact padded preimage for sufficiently large N.
State counts and number of passes/outputs are exterior constants.
The same is true of the output-bit predicate of any fixed
marked-position finite automaton over the original tracks.
The theorem concerns prescribed full physical width H, not
arbitrary input lengths: numeric significant-word semantics can
be encoded by regular leading-zero guards, or the actual source
may take the physical paid length clock. Fixed constant
additional high positions are allowed (e.g. overflow of the sum
of a fixed number of tracks); those are explicit finite symbols
outside the common regular tail. H+O(1)<M for large N.

This includes synchronous fixed Boolean combinations, forward
prefix scans, reverse suffix scans, and fixed cascades that
alternate scan direction. It also includes bitwise ripple
addition of a fixed number of unrelated intermediate tracks
(carry is a finite state), fixed-width subtraction/borrow
and modular addition; final borrow and sign handling can be
broadcast via finite automata if desired. A fixed addition
of r tracks can use ceil(log2 r) extra high positions. This is a
substantive increase over D2674's forward scan on one earlier
physical code. It does not allow arbitrarily long transducer
state, polynomially growing pass count, arbitrary multiplication
of two long transformed tracks, or evaluator output as an
unrelated fresh free track. In particular D2674's conditional
⊕P composition barrier for parity after arbitrary verifier
truth-table evaluation is not contradicted.

## 1. Why direction-alternating cascades reduce to one marked DFA

An output bit at index j is equivalent to acceptance of a fixed
finite automaton reading the original aligned tuple word with
exactly position j marked. Construct a nondeterministic
automaton guessing all state and symbol annotations of all
intermediate tracks, including the current input/output symbols
and state at the local position of each scan. A forward scan
requires next state determined by previous state and input;
a reverse scan requires previous state determined by next state
and input. Both are local adjacent-position tests in the
annotated word, verified by storing just the preceding local
annotation in finite control. Impose correct initial and final
boundary conditions for each directional scan, correct original
input symbols, fixed local emission relation of each track,
and that the final output symbol at the unique marked position
is 1. Finite width only determines how many symbols are read;
all alphabet, local rules and number of tracks/states are fixed,
so the NFA and determinized DFA have constant number of states
independent of N. For a finite acyclic deterministic composition,
the state and emitted output track of each scan are uniquely
determined by original input and boundary state, inductively in
the DAG order. Thus existence of an accepting annotation is
equivalent to the actual output bit; not an arbitrary guess of
the desired result. This is a standard finite-state construction
spelled out here, not a claim that arbitrary PV terms are
regular.

For a concrete two-direction cascade, the explicit marked
machine can be smaller than generic determinization. Suppose
forward state f emits u at each position; subsequent backward
state map is B_u. Reading original symbols high→low, keep f;
on reaching the mark initialize R=B_u and after it update
R←B_u;R (precompose). At end apply R to backward initial state.
This exactly reverses execution order of emitted bits below
the mark, including the marked bit. UpperCascade2682.cascade_exact
verifies this product recurrence for arbitrary state maps, no
invertibility assumption. Executable controls use forward XOR
parity of OR of two original tracks, followed by backward
parity or a noninvertible reset/flip machine; a simpler marked
machine directly computes reverse parity of OR of two tracks.

## 2. Exact bidirectional marked interval product

D2674 proved full-word duplicate-field block product P(d,A)
and variable-lower/fixed-upper descending interval products.
A fixed marked DFA has unmarked transition maps T_0,T_1 for
the all-zero/all-one symbols on the common high tail. Its
finite monoid is again fixed and not assumed invertible. For
arbitrary variable upper bound hi and fixed lower lo, partition
[lo,2^w−1] into at most O(w) aligned dyadic blocks by starting
at lo, taking the largest aligned size (low set bit, or whole
word range when zero), then increasing the lower endpoint by
that size, and scan these blocks in descending order. A block
[b,h) is empty if hi<b, full if hi≥h−1, otherwise use the
suffix words ≤ the low d bits of hi for that block's suffix
width d. Define L(d,A,hi) by one boundary path: if next
hi bit=0 recurse in 0 branch only; if 1 first recurse in 1
branch and then append the entire 0-branch product. Iterativize
by tracking a pending suffix product: whenever hi bit=1
prepend that full 0 product to pending suffix. At leaf append
the duplicated word transformation and the accumulated suffix.
UpperCascade2682.leBlock_exact verifies exact product of the
descending prefix-restricted word list. Thus both variable
lower and upper interval products need O(w²) finite table
operations and no inverse. Each fixed table lookup/composition
has constant-sized Boolean circuit for fixed automaton. The
actual NAND compiler MarkCompiler uses D2674 transformation
vectors, equality-table lookup, actual muxes and this upper
dyadic decomposition.

For marked position j in high regular tail:
  f=floor(j/w), b=j mod w, p=N+floor(f/2)−1.
1. Apply fully completed higher rows via D2674 product over
   [p+1,N+G−2] descending starting from DFA initial state.
2. If f even (lower duplicate), apply one full p word.
3. Process bits of p above b by unmarked transitions, then
   exactly bit b by marked transition for its all-equal symbol,
   then bits of p below b by unmarked transitions.
4. If f odd (higher duplicate), apply one remaining full p word.
5. Apply fully remaining lower regular rows via new
   variable-upper product [N+h−1,p−1] descending, then apply
   unmarked product of the actual low irregular tuple word
   to the resulting state. Test final DFA acceptance.
6. Guard by P≤j<H. For j<P explicitly precompute low irregular
   marked output bit at each P possible mark (P² scans is still
   polynomial); the initial state for those scans comes from
   the same complete high-tail unmarked product. For j≥H bit 0.

Every address operation uses actual short ripple addition,
restoring division by constant w, interval guards and finite
state lookup. All current-parent field words are actual parent
integers (not original reply truth table bits). All low prefix
tracks contain real numeric values of previous padded replies.
No arbitrary inverse operation or solver oracle is hidden.
This gives compact poly(ell) gates, and G grows exponentially
in ell. D2634 identity padding exact to G is unchanged.
The whole automaton construction and gate complexity are
mathematical with an actual native executable, not a machine
checked compiler of arbitrary finite-annotated cascades.

## 3. Actual formed source and controls

ReverseOr2682 targets the actual historical reverse OR parity
source on two prior reply integers a,b and a paid physical
length clock g. Historical binary notation state is packed
as 2*output_so_far+low_state, with current processed index
given by size of the shorter recursion clock prefix. Each
step reads actual bitCode(a,j), bitCode(b,j), computes OR,
XORs with low state, and appends the resulting bit at position
j of the accumulated output. Explicit cap 2^{|g|+1} is paid.
The numerical output drops the one state bit. Current verified
scope of this particular literal Code adapter is recorded
below; the finite-state theorem itself is external from
verified monoid and exact native controls.

Python controls: 288 exact variable-upper finite monoid range
products against explicit descending products, including
noninvertible 2/3-state maps. Six complete native marked
output address tables over two distinct actual padded code
reply integers at N=16,G=12/15. The marked machines are
reverse OR parity (3 states), forward parity→backward parity
(6 states), and forward parity→noninvertible reset/flip
(10 states); each exact table compares against independent
materialization of both directional passes over the literal
packed source bits. 48 sampled physical byte-packed native
evaluations. These small calibration circuits require more
gates than the toy input-G; they do not count as same-G
witnesses. The larger explicit same-G check is recorded below.
Packed physical bit reader/evaluator uses identical D2634
little-endian parent-field layout, and original numeric
pack equality on small calibration cases (prior D2658/D2674
byte-stream evaluator also cross-checked against original).
No claims of arbitrary source closure, full PV₁ unprovability,
or solution Oliveira 5.3. No push.

Actual same-budget native check PASS: N=512, G=262,144,
ell=27. The first two compact circuits output constant zero
and constant one respectively, with genuinely different
irregular prefixes, padded to exactly the same G by the
historical D2634 rule. Their code words are the actual two
tracks scanned by the third source. The compact reverse OR
parity address circuit is 166,652 gates and pads to exactly
G; 48 sampled physical evaluations across the three replies,
including initial/irregular boundary/end/random addresses,
all match (the expected marked output is from independent
low-to-high full scan of both actual physical code words).
Together with the smaller tests, 96 physical sampled comparisons,
288 interval product controls, six exact full native reference
tables. The source third proposal is not the reverse OR parity
of first two truth-table words; it uses their actual code integers.

Literal historical ReverseOr2682 now passes core exact
orBit/prevBit/nextBit, revStep, revAcc_bound, revLoop and
reverseOr numerical execution, revAcc low-state and payload
step. The actual full physical clock constructed from original
n,g is exactly 2*(n.size+g.size).size*g.size using checked
clockMul and clockAdd. The actual formed Code5 source takes
(t,n,g,a,b), reads both previous physical code integers, and
has the verified exact numerical output and paid cap under
the literal stretch. There is no assumption that a separate
clock or a computed state has already been supplied. This
is a concrete actual bidirectional source-class endpoint:
upper/cascade automata constructions are mathematical when
general arbitrary finite transducer DAGs are considered.

Final verification: all 16 printed actual historical ReverseOr
audits PASS, including payload_mod, payload_newbit, payload_address
and source_address. In particular bit j of the actual Code5
output for j<H is exactly the low-state bit of the first j+1
low-to-high steps, not merely a cap or an abstract recurrence.
Together with five clean UpperCascade reports (three axiom-free),
21 principal clean Lean outputs; no sorryAx or extra axioms.
All actual Python controls passed independently of Lean. Total
384 counted interval-product and physical controls, plus six
complete tables. Generic marked DFA recognition/circuit theorem
and asymptotic gate complexity remain mathematical and executable,
not an instantiated Lean compiler for arbitrary finite transducer
compositions.
