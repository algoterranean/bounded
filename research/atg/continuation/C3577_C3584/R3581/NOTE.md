# R3581 — Canonical positive-fiber teaching and VC obstruction under EXP=NEXP

## Main external theorem

Use the actual G3574 canonical/deferred formulation of original
BinaryTDec in the intrinsic formed true universal-open theory
UOpen (not automatically bare PV₁):

    D = ∃ E,Dg ∀ F ∃ Z,a ∀ w
              [B(E,Dg,F,Z,a) ∧ A(E,Dg,F,w,Z,a)].

Here d=|Dg| is the actual internally quantified degree length;
A is the actual G3566 formed reduced matrix and B the actual
canonical baseline condition. The genuine physical first-terminal
word Z is **not** compressed or omitted. For a fixed legal
standard E,Dg,F with timely genuine YES sign, G3574
ReplyFiber3574 shows that the complete canonical B-reply fiber
is precisely the fixed Z paired with the actual verifying
marked assignments. Negative and unmarked canonical fibers
are singletons (NO has a=0; unmarked zero guard has Z=a=0).

Assume the recognizable but nonconsensus standard class equality
EXP=NEXP. Let W be any fixed finite deferred Herbrand source
purporting to win for ¬D. For every exterior integer b≥1 set

    K(d) = (ceil(log₂(d+2)))^b.

There is a genuine ordinary native code family E_{d,b}, legal
at its actual degree carrier, with the following necessity:
for all sufficiently large d, a winning W reaches a real
passing canonical prefix and an EARLY first fresh positive
anchor for which the actual complete canonical reply fiber
has NO isolating coordinate restriction of size ≤K(d).
Every genuine candidate computation/record on that diagnostic
prefix is paid; no forged answer, alternate trace, or arbitrary
negative payload. The first obstruction occurs before the last
deferred anchor; the latter needs only exact sign and actual
physical Z internally, its positive witness can be given
externally in the standard mathematical interaction.

Writing S for the actual exact-width unmarked witness-bit
set of that obstructing F, necessarily

    |S| > 2^{K(d)},
    VCdim(S) > sqrt(K(d)/40).

The second, geometric assertion uses the primary finite teaching
dimension theorem of Hu–Wu–Li–Wang (COLT 2017), not a hypothesis
that a generic representation learner can inspect only a small
sample. Because G3574 fixes Z and the witness marker, the VC
dimension of the full canonical reply fiber (as pairs of bit
words of these fixed lengths) is EXACTLY VCdim(S): adding
constant coordinates cannot shatter any extra coordinate.
Likewise its cardinality is exactly |S|. These are not surrogates
for time or forced receipt information.

Thus under EXP=NEXP alone (no deterministic isolation PRG/hardness
assumption) a finite source whose required early positive
fibers have one fixed polylogarithmic VC-dimension bound on
these actual constructed codes is excluded. The same holds
under a fixed quasipolynomial-cardinality bound, or directly
a polylogarithmic bound on minimum isolating coordinate count,
potentially much stronger than small cardinality. This is an
actual geometric proof-source obstruction, not arbitrary D
nonproof. High VC or multiplicity is NOT sufficient for a
winning source, and PH noncollapse does not force the missing
low-teaching-dimension property. No consensus premise or
ordinary P≠NP independence claim.

## 1. Exact combinatorial teaching resource

For a nonempty S⊆{0,1}^n, a mask is a finite list of distinct
coordinate indices and assigned bits. It teaches/isolate w∈S
if there is precisely one word in S matching the mask. Let
τ(S) be the minimum number of coordinates in such a mask,
minimized over all w∈S. This is best-case teaching dimension
TD_min(S), not worst-case teaching dimension or sample
compression of arbitrary teacher histories.

Elementary bound: if |S|>1, some coordinate varies in S,
since any two distinct words differ at one bit. Split on it
and retain a smaller NONEMPTY fiber; its size at most half.
Repeat until singleton, never reusing a coordinate that has
become constant. Thus τ(S)≤floor(log₂|S|). Indeed if there are
k halving steps down to size one, |S|≥2^k. S singleton needs
zero coordinates, including the old unique width-zero SAT
assignment. This proof does not require computing the smaller
fiber cardinality efficiently; we use it only to certify
existence of a short mask and then enumerate all such masks
with an exact compact decision algorithm. It would be wrong
to claim NP decision directly answers cardinality comparison.

Primary geometric bound:
L. Hu, R. Wu, T. Li and L. Wang, [Quadratic Upper Bound for
Recursive Teaching Dimension of Finite VC Classes](https://proceedings.mlr.press/v65/hu17a.html),
COLT 2017, PMLR 65, 1147–1156,
[full author paper](https://proceedings.mlr.press/v65/hu17a/hu17a.pdf).
Definitions 1–2 in §2 define TD_min and recursive teaching
dimension RTD; Theorem 6 in §3 proves RTD(C)=O(VCdim(C)^2),
with explicit numerical bound stated in the introduction
39.3752 v²−3.6330 v. In particular for v≥1 use safe constant
40 v²; v=0 means a nonempty class is singleton. Since
TD_min(S)≤RTD(S) directly from the recursive definition,

    τ(S) ≤ 40 VCdim(S)^2   (for nonempty S with positive VCdim).

This theorem is imported mathematical prior art, not
newly proved in Lean. It is exactly a theorem on subsets of
a finite Boolean cube, requiring no syntactic CNF property.
Coordinates of S are actual assignment bits; the marker
bit is fixed and irrelevant. On pairing with a fixed physical
Z, any subset including a Z coordinate or the marker
cannot be shattered, so VCdim of complete reply bit
fiber equals VCdim(S). The actual bit representation and
source family are the historical raw Val checker, not an
arbitrary projection of a set with unconstrained hidden traces.

## 2. Deterministic compact mask extraction under decision collapse

Fix one ordinary compact verifier generator language before
the proof is chosen. A self-delimiting compact description
contains:

* program p, compact data x (including binary d if needed),
  and an actual unary log-cap ℓ;
* a list of distinct binary coordinate addresses with bits,
  each address fitting ℓ+O(1) bits;
* mode (existence, two distinct witnesses, or bit-existence)
  and if appropriate a binary address j.

Run p(x) capped at 2^ℓ ordinary steps (fixed universal
polynomial overhead paid). It must generate an actual raw
historical CNF F. Malformed/timeouts return default.
Compute exact assignment width n≤|F| (legal raw grammar);
then guess one or two actual width-n unmarked assignments
and check the actual Val with marker, mask restrictions,
distinctness (in mode TWO), or requested bit (mode BIT).
Mode EXISTS with empty mask decides genuine SAT. All branches
of these predicates take 2^{O(m)} time for compact message
length m, since ℓ is unary, explicit F/witness size bounded
by 2^ℓ and mask explicit in compact message; malformed masks
reject. This is one fixed NE⊆NEXP language, not a separate
oracle fixed retrospectively for each generated formula.
EXP=NEXP supplies one fixed deterministic EXP decider A*
for these modes.

Let d be a large standard degree length. Write QP(d)=
2^{(log₂(d+2))^c} with exterior fixed c, different c
allowed at finitely many stages. If the current raw formula
is deterministically generated in QP(d), choose exterior
ℓ=polylog(d) sufficient to pay the generator and explicit
formula. Then n≤QP(d). Enumerate ALL masks of at most
K(d) distinct coordinate indices and Boolean labels
(including empty mask), number at most

    (K+1)(2(n+1))^K = QP(d)

because both K and log(n+1) are polylog d. The actual compact
query for each mask is of length polylog d, including its
coordinate indices and the earlier fixed generator recipe.
Use EXISTS and TWO to select the first nonempty
singleton restriction. If one exists, independently query
BIT for every address j<n using this same mask and same
generator recipe: since exactly one actual Val word
matches it, all answers are bits of that word. Reassemble
the exact historical marked assignment and verify actual
Val. This is genuine output reconstruction at QP(d)
total time. On failure of the full mask roster, we have
precisely τ(S)>K(d), not merely before some heuristic
budget expired. Empty S is detected by EXISTS empty;
for S nonempty, exact decision is available independently
of whether singleton search succeeds.

No exponentially long adaptive assignment prefix is
placed into an EXP input. This is the key search-decision
distinction: compact mask indices cost polylog d even
when physical assignment is huge, whereas conventional
full prefix may cost QP(d) bits and an EXP algorithm on
that physical prefix may exceed the real elapsed cap.
The certificate of uniqueness uses negative answer to
TWO after the decision algorithm, not a coNP claim about
the existence predicate itself. G3406/G3414 previously
solve arbitrary compact witness search via deterministic
Valiant–Vazirani isolation from nondeterministic/SAT-oracle
circuit PRGs and EXP=NEXP (also S₂¹ witnessing).
No such PRG is assumed here; low teaching dimension
gives an elementary all-masks alternative.

Optional stronger roster, same pay: before mask enumeration
try the fixed all-zero word and all deterministic program
descriptions of length ≤K(d) on explicit F with cap
2^{K(d)}(|F|+2) ordinary machine steps, accepting outputs
only if actual Val. This roster has ≤2^{K+1} programs,
fixed polynomial simulation and checking overhead, total
QP(d). It avoids counting a simple full-cube tautology as
a recovery obstruction merely because every exact
isolating mask is long. A surviving obstruction with this
roster has high teaching/VC dimension AND no verified
assignment produced by that specified program menu, not
just high VC. The numerical VC theorem doesn't require
the program roster and no program-hardness from VC alone
is inferred. This is a finite paid tool within the same
actual solver, not an arbitrary-source uniform
normalization or a new named complexity hypothesis.
R3549 already analyzed compact easy program premises.

## 3. Actual canonical-deferred finite source replay

Suppose UOpen proves original ¬D. G3574 exact model
equivalence and classical completeness/Herbrand produce
one fixed finite deferred source: its standard ordinary
formed terms produce raw F_i from E,Dg and genuine
preceding complete (Z,a) pairs, with deferred w terms
evaluated after their prerequisite replies (possibly
depending on the same F's own Z,a). Order F instances
by the finite syntactic dependency order. A completely
passing standard set of chosen actual replies defeats
this supposed universally winning source.

Use ordinary actual native self-specialization from
R3541/ROOT2855/G3414: fixed program label p0 contains W,
b, the compact decision algorithm A*; hardwire binary d,
regenerate exact same dense native code E_{d,b} by actual
standard polynomial-time compact code constructor. E is
a fixed standard program schema; its code size poly(log d),
Dg materialized as actual canonical word of length d,
legal actual header/rank/decoder fields as in G3566.
Use fixed exterior stage-specific polylog time caps for
compact generator recipes, chosen by the finite
resource induction below. No new arbitrary all-model
object compiler is asserted.

E on arbitrary raw X computes F_i in dependency order,
replaying strictly earlier actual physical replies.
Unmarked zero case has exact canonical Z=a=0.
Malformed marked raw returns genuine NO. For a genuine
legal first-occurrence raw F_i, evaluate exact SAT
existence through the fixed compact generator: p_i
regenerates same E,Dg and all earlier complete (Z,a),
then evaluates W_i and STOPS before current sign
or mask search. If X equals F_i, halt at the actual
computed correct sign. This branch needs no witness
selection before its own termination, important on the
first obstructing YES. On a repeat, first-match
deterministic sign/record is unchanged; canonical earlier
chosen a reused.

If X has not yet matched and replay needs the reply at
i<r, compute the real entire Z_i by simulating the
actual SAME E on F_i; it stops at its first matching
round h≤i before attempting to generate its own receipt.
For NO use canonical a_i=0; for YES run the above actual
mask roster (optionally preceded by easy programs)
to produce a real marked Val witness. If recovery fails,
abort the replay and default NO on current unmatched X.
The actual machine is thus defined on every ordinary
input even if a witness obstruction arises. No
unbounded prospective history is computed. Earlier
recursive executions only need strictly earlier
reply reconstruction. This gives a well-founded
ordinary physical simulator; no same-stage recursion
to obtain its own Z. Off-list X may default NO.

Induct over the fixed r, as in G3414: W_i's actual FP
terms can read the whole prior Z,a, so their running
time and output lengths are polynomial in the actual
paid bytes, not in just d. If all earlier replies were
recovered, their lengths are QP(d) by induction; then
new F_i and its deterministic generating computation
are QP(d). Pick sufficient ℓ_i=polylog d, use A* and
mask roster from §2, still QP(d) (program source,
algorithm exponent and fixed b already fixed). Native
simulation/packing polynomial in actual elapsed, code,
raw input length and physical widths; original clipped
clock exactly (d+1)(t+1)+1 bits when expanded. Count
its complete physical size, though reduced Z,a is all
the source needs. Each successful stage and genuine
first-match execution on that prefix remains QP(d).
In particular for sufficiently large d all actual queried
elapsed t≤2^d≤(|F|+2)^d. The original variable-degree
clock truly accepts without constructing an unneeded
full intended time horizon. The precise actual formed
decoder then accepts the reduced matrix. Merely knowing
sign/time without materializing the whole actual Z
would not justify W_i evaluation; ROOT3575 proved the
generic indexed-access hardness even for fixed sign/witness.

Now follow W on this actual candidate E,Dg. At any
fresh YES before the final needed anchor, if the roster
succeeds, select precisely that deterministic verifying a
and continue with the real Z. If roster fails, stop
the diagnostic at that first hidden-witness obstruction.
The physical E computation on that actual F already
halts at the correct YES sign and timely real Z
without needing the failed search (it is a first match).
There exists genuine a since compact existence was
true, so G3574 supplies a nonempty all-w-successful
canonical reply fiber at that anchor. The previous
prefix is genuinely passing; every previous NO is
actual UNSAT, every successful earlier YES genuinely
Val. This is not a false reply induced by an unread
clock. We did not need to select an obstruction witness
efficiently: the entire mathematical fiber is the
actual object quantified in our conclusion.

If no such early obstruction occurs, all earlier
canonical replies are reconstructed, and at the final
anchor the actual E matches and decides the sign
correctly. The final YES witness can be selected
externally by unrestricted standard search, since
no further anchor generation needs its output inside
E. Actual Z is already determined by the real halting
run; canonical B holds on that choice. Every deferred
w, including those computed from this actual Z,a or
other prerequisite replies, passes: YES with genuine
a regardless of w, NO actual UNSAT hence no genuine
w, guards pass. This is a fully successful interaction
against W, contradiction. Therefore if W is winning,
for each sufficiently large d the diagnostic must stop
at an early first fresh positive fiber where the
actual mask roster fails. Apply elementary and primary
teaching bounds to conclude |S|>2^K and VCdim(S)>
sqrt(K/40). If the optional easy program menu included,
none of its verified positive witnesses exists at
that anchor either. All assertions refer to the
specific code family and actual prefix, not every
possible witness choice/source trace.

This argument handles arbitrary fixed r **subject to
recovery** or gives the stated necessary geometric
obstruction on any winning source. It does NOT prove
that such high-teaching-dimension, hard positive
fibers cannot occur in a genuine winning proof. The
exponent b is exterior and selectable; for different b
the actual code family may differ. Thus a source with
one uniform polylog VC bound along all these necessary
prefixes would be refuted (choose b beyond twice that
bound's exponent, plus constants); no inference that
W's ordinary syntax implies that bound. The raw formula
could have exponentially many verifying words even on a
short code or simple formula. High witness multiplicity
and VC dimension can also arise trivially from free
variables; the optional program menu illustrates why
geometry alone is not proof of search hardness. Ordinary
PH noncollapse does not supply small teaching dimension.

## 4. Main limits and prior comparison

The canonical reply fiber eliminates *spurious*
negative-witness and trace freedom; it does NOT
eliminate true witness selection on positive earlier
anchors. Exponential decision collapse alone does not
generically give exponential witness search (Impagliazzo–
Tardos oracle separation as reported in IKW 2002 §4.2).
G3414 already handles arbitrary witness sets using an
additional standard circuit-hardness hypothesis for
derandomized isolation; G3422 stronger EXP^NP=EXP
handles adaptive search directly. R3541/R3549 and
ROOT2007/A2013 give alternate easy-witness or
isolated-length sufficient conditions, with substantial
overlap. R1269 considered sparse/unique witness
retrieval with hardness. No broad novelty claim;
the new geometric detail here is exact min teaching
dimension of the literal G3574 canonical reply fiber,
short coordinate-mask enumeration with fixed compact
decision language, and its arbitrary-round first
obstruction threshold from Hu et al.'s primary
quadratic teaching-dimension bound. This is not a
generic compressed observation claim.

No credible standard PH-noncollapse-only premise
has been found that precludes the resulting genuine
hard-positive fiber. EXP=NEXP itself is nonconsensus;
our obstruction under it is weaker than arbitrary
nonproof, and even under PH noncollapse in addition
the geometric class of possible source fibers is
unrestricted. Actual ordinary negative D independence
remains unresolved. The opposite oracle result and
positive PH-compatible oracle calibration already
R3559/R3565 are not repeated.

## 5. Verified components and reproducibility

Isolation3581 has four freshly checked Std principal axiom
prints (one axiom-free, no sorryAx/errors/warnings).
They verify exact Boolean partition lengths, a nonempty
half choice under cap 2^(k+1), the numerical halving
bound, and that a fixed trace paired with a unique
valid masked witness gives the exact singleton pair.
The full finite teaching theorem and compact algorithm
analysis above are external mathematics, not Lean
formalization of EXP=NEXP or Herbrand proof extraction.

controls.py: 355 explicit finite Boolean concept classes
encoded by actual raw historical CNF (omit-one-word
clauses, plus literal tautology to enforce exact width),
23,795 real Val evaluations in support and singleton
queries, 585 minority mask steps, 1,875 existence/
distinct/bit modes, maximum finite fiber 13. Exhaustive
all nonempty 3-bit classes and 100 fixed seeded 4-bit
classes; exact min mask and VC dimension by finite
enumeration. A fixed actual native YES machine produces
real history and clipped clock; 513 actual literal old
Q checks retain the identical full Z when alternative
genuine Val witnesses are substituted, 348,741 total
trace bits. This directly grounds the signed positive
fiber, not a proof of full G3574 canonical reduction
from Python or a generic solver. Six source/log/replay
hashes sealed; replay with pinned Lean4.26 and archived
native raw Val. No commit/push.
