# R2817 — stage-clock native replay, free repeat-only elapsed metadata

No BRCP/coverage variants, paid marker or hull. Integrates R2801
fixed genuine clock layout with D2810 first-repeat witness descent.
New actual stage-clock wrapper and precise timing/length theorem;
not arbitrary proof normalization or unrestricted independence.

## 1. Source theorem and information allowed

Use unchanged actual D challenge: for each raw F and submitted
w the same deterministic first-terminal packet Q at unary
degree d has a genuine Val witness for YES or rejects submitted
w for NO. It need not certify ambient UNSAT. Suppose fixed
finite flattened FP Herbrand/KPT source W has r stages.
At NEW raw keys all candidate F,w may depend arbitrarily on
full genuine previous packets (no global transcript decoder).

At first occurrence i of a legal raw F_i, use D2810's first-context
decoder H_i(e,d,full prior packets,F_i,w_i,s,metadata). Enumerate
all binary summaries |s|≤h(d) and metadata possibilities below,
including current submitted w_i itself in the witness list.
Premise: whenever a later stage repeats F_i with a verifying
submitted witness and earlier actual Q packets all passed, some
first-context decoded candidate using that later actual metadata
and a permitted s verifies on F_i. It need not equal the later
witness. H_i must be fixed total ordinary FP on its genuine and
hypothetical inputs. This explicit source-local descent premise
applies to the specialized e_d as well, not just benchmark codes.

**New freely available metadata:** for all later records, exact
BINARY elapsed, degree, rank/table size and physical capped-clock
field lengths can be inferred from their first-match stage index
(there are only r possibilities, plus a fixed dummy guard branch).
Sign bits may also be enumerated. Full physical chronology and
outer record sizes additionally require actual raw formula length;
marked YES witness length requires its actual formula width.
These are free if the later query repeats a known first-context raw
key (including F_i), or if the relevant raw lengths/widths are
known expressions of first context and stage indices. They may
instead be included in the charged summary, or freely enumerable
at extra O(log d) bits for fixed r if bounded by a fixed polynomial
in d. No claim arbitrary later new raw formula lengths can be
predicted from first context. All supplied lengths are binary
numerical fields; materializing them in unary is not free.

Under this premise with h(d)=o(d) (or sufficiently small linear
coefficient for this fixed source), no W universally wins. This
strictly extends the repeat-only theorem by allowing exact
stage-dependent clock/elapsed metadata, even though actual
full previous chronologies remain arbitrary for selecting NEW
raw keys. It is not ROOT2799's global short transcript decoder.

## 2. Actual staged native wrapper

Compile a literal legal two-work-tape source E (unread append
output ignored by outer; if YES, store selected witness in
designated work region before source halt). Give distinct
designated LIVE barrier states B_i for unfinished phases i<r.
For given integers L_1,...,L_r≥1 the outer actual historical
five-tape native decision table has a counter on work tape 3.
Current phase i:

- Initialize first L_i counter cells to ternary-1 (binary
  zero), move right each time and rewind exactly L_i updates.
  Original source tapes and input head retained; counter head
  returns to origin. Old counter suffix never inspected.
- Each tick executes ONE live source update unless the source
  is terminal or already at current barrier B_i, in which
  case freeze both source tapes/input/state for that tick.
- Increment L_i-bit little-endian counter by a fixed L_i
  visits, then L_i rewind moves, carrying overflow in finite
  control. No data-dependent skip.
- At overflow final rewind: if source terminal, halt outer
  with saved exact sign. If at B_i, move to next phase setup
  while retaining all source tapes/state/head; B_i is not a
  barrier in phase i+1, so its genuine transition resumes.
  If unfinished or no next phase, outer NO as budget failure.
  No later idle rows after the outer true terminal.

Each phase executed at cost

    Delta_i = 2L_i + (2L_i+1)2^L_i.

If source first halts in phase i within 2^L_i ticks after
previous barriers, actual first outer terminal elapsed exactly

    T_i = sum_{j≤i} Delta_j.

This is independent of input bits and source speed within each
phase. All states indexed by phase, source state, counter
position and carry; O((q+2) sum L_i) states, every native scan
row legal and explicit, generation FP from literal E and
unary L_i. Python stageclock.py uses actual historical table
serializer/parser and five-tape interpreter, with real barrier
resume and distinct input-dependent terminal stages. For Ls
[1,1,2] actual T=[8,16,40], 31 genuine input controls plus
one budget failure passed. Source is a tiny actual toy; full
self-specialized decoder interpreter is external compilation
using inherited L1249/D2810 code construction, not implemented
in this fixture.

## 3. Noncircular exact staged first-match replay

Use literal native self-specialization as D2810: source template
p receives its own literal bytes, unary d and fixed source/
decoder descriptions, constructs its exact own inner and outer
marked native code e_d by the fixed polynomial table compiler.
Choose L_i=C_i(h(d)+ceil log2(d+2)+1), fixed increasing constants
C_i sufficiently large for actual physical simulation costs.
All L_i, code size and binary T_i are polynomial(d). Unlike a
single huge exact duration R2801, the T_i grow enough between
stages to pay prior actual chronology expansion. Source stores
the relevant prior exact F,w and selected witness/packet data.

Phase i starts by completing earlier pending replay IF any.
For previous new raw key G encountered first at stage j<i,
simulate the SAME outer literal code e_d on G and collect its
actual first terminal through T_j; reconstruct canonical
historical packet with d clock and actual selected witness
if YES (witness stored/read from genuine work region or
deterministically recomputed from its earlier context).
Then evaluate W_i with all prior actual bytes. For repeat raw
F_i use earlier first history and selected witness consistent
with raw identity. For new F_i enumerate first-context witness
menu as §1 using all s and metadata possibilities, select first
verified witness if any (else NO sign). Compare actual external
F to this generated raw using a prefix scan of at most
|F_i|+1 bits, verify right sentinel if full equal, rewind
on mismatch. Ahead-of-time parse/scan of enormous external F
is NOT allowed: prior phases must have budgets independent of
later larger input. Only generated F_i is syntax checked; exact
raw match inherits that check. On match, complete source
terminal sign and let wrapper freeze until phase boundary.
Otherwise store new/repeated key data and reach barrier B_i.
Crucial timing: reconstruction of the CURRENT new key's
T_i history is DEFERRED to phase i+1. Never simulate current
incomplete exact duration inside same phase. At repeat, older
first history can be reused. After last miss source rejects;
guard cases handled canonically. Off-list huge inputs need
only bounded prefix comparisons.

Well-founded induction: earlier phases produce deterministic
canonical genuine replies; on input G with first occurrence
j, actual e_d follows same earlier prefix/context (bounded
comparisons only), reaches source match j, halts through T_j.
Thus any simulation of that G in a later phase terminates exactly
at already established T_j. There is no dependence on current
T_i data or future replies in its execution. Future *hypothetical*
metadata lengths are computed from public T_j formula and stage
indices, not by simulating future runs. The e_d literal template
computes T_i from chosen constants before any witness list
enumeration; unlike guessing actual lengths of a timing-variable
solver, no circular budget or guessed-duration fixed point.

Rate choice: let b=h(d)+ceil log2(d+2)+1. For each phase i the
actual sizes/time of earlier packets are ≤2^{K_i L_{i-1}}
poly(d) for proof-fixed K_i, as raw sizes are bounded by
finite earlier source FP term composition, and physical
history size polynomial in |e|+|F|+T_j+d. Simulating earlier
same code costs polynomial in its length, query length,
actual T_j and standard interpreter overhead. Current source
FP evaluations, menu selection and the 2^{O(h+log d)}
summary/metadata combinations have total cost at most
2^{A_i(h+L_{i-1}+log(d+2)+1)} for proof-fixed A_i
(use L_0=0). Constants absorb any finite recursive earlier
simulation work. Choose C_i recursively larger than
A_i(1+C_{i-1}) with strict slack, so actual source completes
phase i within 2^{L_i} ticks for every relevant reached
external query and earlier bounded mismatches. The compiler
exponents are fixed by the universal interpreter and actual
fixed decoder functions, not by numerical C_i; literal table
size polynomial d with constants absorbed at large d.
Therefore all true T_i are paid. Since largest L_r=o(d),
log2(T_r)=L_r+O(log L_r)≤d eventually. Likewise a suitably
small linear h coefficient suffices. All T_i≤2^d≤(n+2)^d
even for shortest raw F. Actual checked original one-hot
capped histories, not fake padded or later idle records.

## 4. Why metadata computation is sound and its exact limit

A valid prior key's actual first match is some stage j; on
repeat its same recorded elapsed T_j retained. For each menu
enumerate all (r+1)^O(r) hypothetical first match stage IDs
and guard-dummy branches plus fixed finitely many sign bits.
At each guessed j, actual native rank is fixed by outer code
e_d and degree d fixed. Unary time field length T_j, degree
length d, clock field shape (d+1)(T_j+1) one-hot bits and
exact framing (e.g. historical ClockRecord.rectangle) are
computable by binary FP arithmetic, independent of raw n or
clock cell values. Exact packed chronology size instead is

    (q+2)*width(q)+(T_j+1)*(q+2+(n+2)+15*(T_j+1))+1.

Thus for known key n and width its entire canonical physical
packet length (including YES marked assignment width+1 or
fixed NO dummy) is free from numeric metadata. For previously
unknown later keys whose raw size/width are bounded polynomial
d, enumerate the possible n,width as extra O(log d) information;
or reconstruct from charged summary. Arbitrary new later
formula size may be exponential in previous phase but its
actual binary n can then carry Ω(L_{j-1}) bits. It is
NOT a priori determined by j; no free trace length assertion
in that case. Lean exact_raw_length_delta proves original
actual accepted packed shape increases exactly (T+1)delta
when raw length increases by delta at fixed q,T. This
establishes the remaining information charge, not merely
a loose cardinality bound. No assumption that actual
packet contents are recoverable from their lengths.

Play W with genuine exact staged packets. At each first key
the menu includes first submitted witness, hence true selected
YES always verifies and NO means submitted fails. On repeat
prior YES remains valid; prior NO plus later verifying w
would by premise yield an earlier verified menu member
(the actual later metadata is among enumerated possibilities),
contradiction. Every actual Q therefore passes by finite
induction, defeating W. This uses full prior history content
for NEW raw keys while charging only residual information
for repeat witness descent. Source-restricted theorem only;
no arbitrary proof normalization, ambient negative soundness,
true SAT model, or independence theorem.

## 5. Verification scope

StageShape2817.lean imports original PaperIIPCMSizeSynthesis:
five fresh clean endpoints for stage duration sum/strict
increase, actual historical decision trace raw-width delta,
and clock rectangle encoded shape independent of multiplication
base. Only ordinary Lean axioms, no sorryAx. Native Python
31 actual staged-wrapper inputs plus one deterministic budget
failure (exact T/sign, source tape contents and all preserved
head positions; counter reset), no universal decoder compiler
or all-stage native induction formalized in Lean. Mathematical
proof of phase invariant, staged self-specialization and
time recurrence external as above. Earlier D2810/R2801 checked
modules reused conceptually, not counted again. No new
credible general proof premise or novelty claim. No push.
