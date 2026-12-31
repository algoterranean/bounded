# ROOT3647 — simultaneous positive-witness search consistency; literal native specialization

## Main external theorem and precise scope

Let U be the true universal open theory of ordinary FP word functions. Fix any
external countable collection of polynomial-time witness tests R_i(F,w) on
marked raw strings, with ordinary witness length polynomial in input size for
the NP interpretation. For each i form SearchR_i:
a native search code E_i and positive degree carrier D exist such that for
every marked F and marked supplied w, when R_i(F,w) holds, a genuine first-YES
history of E_i on the *raw input F alone* exists within (|raw F|+2)^d,
d=|D|, with actual captured marked output a satisfying R_i(F,a).
A malformed/unmarked F or w and a false verifier guard request no history.
The leading legal code fields and degree are always required. Capture is
literal output and not the supplied witness slot, as in ROOT3639.

**External theorem:** a model of U exists satisfying all SearchR_i simultaneously,
even with a single common nonstandard degree carrier D for the external
collection. For any relation admitting no ordinary polynomial-time algorithm
finding a witness on every YES instance, its individual sentence is thus
independent of U (and sound universal subtheories). This includes SAT under
P≠NP; unique-witness search under relevant hardness; factorization under
an explicit FP search hardness assumption, using a polynomial-time verifier.
This is **positive promised output search**, not ordinary signed total
decision D; no model of full S₂¹/T₂/PA or all-input timeout clock claimed.
For a family of hard relations we get a model satisfying every positive
sentence, not arbitrary mixtures of truth values.

The contribution is the precise simultaneous external construction with common
degree and original native physical output, not priority for accepting-search
unprovability. Sazonov, [A logical approach to the problem P≠NP? (MFCS 1980)]
(https://cgi.csc.liv.ac.uk/~sazonov/papers/MFCS80.pdf) and the modern
[CslibFrontier SazonovSAT formalization]
(https://www.cslib.io/cslib-frontier/CslibFrontier/Logics/BoundedArithmetic/SazonovSAT.html)
are direct prior art for positive-search independence. Full reference PDF
could not be recovered by web this turn; prior C2777 review documented precise
standard-vs-object distinction. No novelty claim until checked.

## 1. Actual standard physical specialization, no self-description circularity

Fix a standard *native search* template C with two ternary work tapes,
read-only raw input and append-only output. It takes a finite framed
parameter p on work tape A starting at head0, B blank, plus raw F on input.
Construct Gen(C,p) as follows: prepend 2|p|+1 states, write bits of p as
nonzero trits 1 and 2 on A for |p| transitions, rewind exactly |p|, enter
shifted template with original input/head and output unchanged. Blank tail
delimits data. Shift **all** original destinations, including q/q+1 terminal
states, by the offset. For each state emit all 36 actual scan rows, even
off-invariant ones. Recompute exact native rank/width and dense marked
serialization. Gen is ordinary FP in literal C,p, with actual state count
q+2|p|+1 and checked quadratic bound on physical code length. This is the
actual native code formation, not a source-language string of instructions.

A fixed conventional universal interpreter can run in this template:
serialize finitely many work tapes, symbols, head markers and control into a
delimiter-framed binary configuration on one of its trit tapes. Scan/copy to
the other tape to simulate each step, extending by one cell as needed.
One fixed program or a fixed finite set of source algorithms has constant
alphabet/control size. A complete scan, bounded search for a marked head,
and rewrite of the finite configuration costs polynomial in its current
size. Copy the raw read-only input and framed parameter first, and maintain
an ordinary output buffer, then emit its bits on the original append-only
lane before the actual YES state. Hence ordinary finite many-tape computation
has a standard polynomial-overhead search-native implementation, including
output writing. This is a standard external simulation construction,
not a complete checked universal native interpreter in the present module.

Let s be the ordinary source program (finite query generator and replay
algorithm) and take p_j=frame(C,s,binary(d),j). The actual fixed legal
template reads these data. It can compute the literal E_j=Gen(C,p_j)
for itself and every other verifier tag by running the same finite-table
constructor on the supplied actual C and source bytes, regenerating the same
parameter frame. No recursion-theorem magic, no externally precomputed
reply table in the visible code, and no self-referential literal bytes of E_j
inside E_j: only fixed C and s are stored. The old native history packer
stores an actual elapsed t, with all t+1 rows and actual horizon-induced
padding; the clipped clock is polynomial length in d,t, not exponential
in nominal (n+2)^d. Exact physical first terminal serialization and capture
are inherited from actual trace and outputRecord modules. The general
interpreter's whole correctness proof remains external; checked pieces
are explicitly listed below.

## 2. Arbitrary finite source and shared clock

Given any putative U proof of inconsistency of a finite family of SearchR_i,
conjoin them with a *shared* degree variable and any finite degree lower
bounds. Herbrand extraction for this universal theory produces a finite
causal roster W_1,...,W_r of open challenges tagged by the relation index;
each query sees all actual leading code/degree fields and previously supplied
physical receipt tuples. Nesting is flattened in dependency order, including
queries to other tags. The fixed W_i consist of ordinary FP function symbols
and finite compositions. The static legal-code fields are computed from
Gen above, and actual unary carrier D is materialized in polynomial(d).
A challenge with unmarked F or w, or false R, gets fixed dummy fields;
repeat the exact same tuple on repeated invalid keys.

On input f to E_j, recompute the entire roster sequentially:
if a valid challenge at stage i has tag j and raw input f, emit its supplied
verified raw witness and halt YES (the output capturer supplies the final
marker). Otherwise, for each earlier valid nonmatching challenge (h,F_i,w_i),
replay the **literal** E_h on raw F_i, collect its genuine first terminal
trace and actual output, and use that exact packet for the next stage.
If no valid match occurs, default NO. Equality is raw input and tag equality,
not witness equality. The construction never relies on knowing whether an
unlabeled input is YES.

For rigor, induct on chronological i. Previously constructed finite
trajectory is fixed. On a valid query at stage i, its actual E_h run
reconstructs exactly the prior trajectory until its first valid matching
tag/raw input at index j≤i. Calls it makes during reconstruction correspond
to strictly earlier first-match indices than j. By induction each such call
returns exactly the earlier actual history and captured output. At j, it
halts with the submitted witness there; that remains valid for every later
same-tag/raw query, even if a different witness is submitted. Thus any
replay has finite depth≤r, and the same actual query pair yields the same
whole receipt fields; Skolem congruence is respected. Choose the numeric
physical output length equal to actual emitted bits and retain exact marker
and bit values. Invalid queries are vacuous and consume no trace.

For each stage, code generation, guard verification, queries, actual native
interpreter overhead and recording/repacking prior complete rows cost a
fixed polynomial in d once the prior stages' lengths are polynomial in d.
This is a finite composition of fixed polynomials because r and template
are fixed by the hypothetical proof; strict earlier replay nesting may
multiply a finite constant, not introduce any dependence of the depth on d.
All actual reached receipt runtimes t≤C(d+2)^k, for fixed C,k. Taking a
sufficiently large ordinary d ensures every such t≤2^d≤(|F|+2)^d, and
every prescribed finite lower bound on d holds. The entire finite source
is answered consistently in the standard model. It contradicts its
claimed finite inconsistency. Compactness, including degree > each
external standard numeral, gives the announced simultaneous model. No
assertion of an internally quantified verifier enumeration or global
polynomial search machine in the standard universe.

If an ordinary polynomial witness generator fails to exist, then ordinary
SearchR_i is false: a code with standard finite d could be run for
(|F|+2)^d and its actual output checked, yielding a polytime witness
generator on every promised positive input. Thus standard soundness rules
out positive proof and the finite source rules out negative proof. For SAT,
ordinary decision/search equivalence is classical. The missing object-theory
direction is *totalized* signed time-bounded decision, not supplied by
this result. For TFNP predicates totality may hold standardly and fail in
a U model; no proof over U augmented with actual totality or U_b is inferred.

## 3. Mechanized scope
PromiseSchema3647 supplies literal 15-slot historical formed syntax for any
supplied actual two-place verifier; separately checks submission and capture
environments, matrix semantics, and bare negative proof exclusion from a
supplied UOpen model. ActualVerifier3645 independently closes existential
representation for standard FP tuple predicates via earlier A2438, subject
to ordinary external algorithm hypothesis and explicit mark convention.
SearchSpecialize3647 proves actual table parse and polynomial physical
size, row lookup and shifted destinations. FirstReceipt3647 is the tagged
first-valid witness stability algebra. The full simultaneous model proof,
finite Herbrand extraction and universal interpreter are external and
require conventional proof review; do not label them wholly Lean verified.

LoaderStep3647 additionally checks actual native selected rule, physical
write/rewind/enter step with exactly preserved other lanes and input/output.
Native controls used pinned original search machine serializer/parser and
a literal one-state output copy template: 366 actual native runs, 21,639
transitions, 176,040 serialized rows, all exact. This fixture includes empty
and trailing-zero data and shifted terminal states; does not implement the
arbitrary proof source or universal interpreter.
