# R3629 — conditional independence of fixed disjoint NP-pair promise separability

## Main result (ordinary recognized complexity problem, exact form)

Let (A₀,A₁) be any fixed disjoint pair of ordinary NP languages,
with fixed polynomial-time open witness relations R_b(F,w),
including actual witness length and encoding guards. A separator
is an ordinary deterministic polynomial-time machine returning
b on every F∈A_b; outside the pair its output is unrestricted.
Use the following natural **promise-correctness** machine sentence
in true universal FP word arithmetic U:

    Sep(R₀,R₁) := ∃ E,D,leading legal-code fields
        ∀ F,w ∃ actual terminal fields
          [Legal(E,D,lead) ∧
           (Marked(F) ∧ R₀(F,w) → TimelyNO(E,D,F,receipt)) ∧
           (Marked(F) ∧ R₁(F,w) → TimelyYES(E,D,F,receipt))].

Timely is the actual historical first-terminal trace checker and
clipped clock, physical n=raw input length and physical d=|D|≥1,
clock (n+2)^d. Receipt has actual t,q,b,n represented by length
carriers, historical marked full trace Z and clipped clock K;
unused legacy assignment slot is dummy. This is a deterministic
signed decision-machine separator, not a request for a witness
search output. Crucially if neither submitted verifier holds,
NO terminal computation is required by this formula. Leading
static legality is still required. Every pair member is bound by
the corresponding genuine witness; different genuine witnesses
for the same input cannot demand opposite signs by disjointness.
Unmarked F has no promised label. Standard truth is exactly
ordinary P-separability: a standard witness to Sep can be clocked
on every input for at most (n+2)^d and defaults arbitrarily on
timeout, making a total ordinary polynomial-time separator; no
timeout occurs on promised members. Conversely any P separator
has a legal native implementation within some standard degree
and supplies actual signed histories on promised inputs.

**Theorem.** For every fixed actual disjoint pair, U cannot prove
¬Sep(R₀,R₁), unconditionally. Consequently if that pair has no
ordinary P separator, both Sep and ¬Sep are unprovable, i.e. this
fixed-pair promised-correctness formulation is independent of U
and of its sound subtheories (including ordinary PV in the usual
LPV presentation). For the exact archived intrinsic language,
the same conclusion applies to the literal formula when the
actual R₀,R₁ witness testers are supplied as formed OpenFormula 2:
G3614's checked `closed_sound_UOpen3614` transfers **any actual bare
historical derivation** to all UOpen models, so external first-order
completeness routes any bare negative proof to the U Herbrand
argument below. No arbitrary unverified translation of an external
verifier into intrinsic syntax is part of that conditional transfer.

A recognized standard sufficient premise for a hard pair is
**P≠UP** (strict, not known to follow from P≠NP); a concrete
cryptographic sufficient premise is an ordinary injective OWF
(e.g. length-preserving one-way permutation). Therefore this is
a substantive alternative conditional independence result under
a conventional complexity/crypto premise, not a renamed modified
SAT clock. No new conventional P vs NP or full S₂¹/T₂/PA
independence is asserted. In particular, the prior actual D
includes all malformed-free inputs even when no witness has been
submitted; the present pair sentence deliberately expresses only
promise correctness, the natural definition of separator. The
extra global terminal-totality conjunct in a nonstandard model
has NOT been shown equivalent to it. Standard clocking equivalence
alone does not justify that proof-theoretic equivalence.

## 1. Defeating an arbitrary finite classical source

Suppose U proves ¬Sep. By ordinary Herbrand for universal theory
with equality, Skolemize Sep with E,D,leading fields as constants
and a tuple of terminal receipts depending on the actual F,w.
A finite set of open term instances is inconsistent. Flatten
proper nested Skolem subterms first to obtain a fixed finite
causal roster of query generators W_i. Each W_i is ordinary FP
in the constant tuple and earlier whole physical replies (no
special proof grammar). The two implication checks see the
submitted F,w at the current call before its receipt. Invalid
calls still have true leading legality; a fixed dummy tuple
satisfies both vacuous implications. The same evaluated query
pair can always reuse its reply to preserve Skolem consistency.
For a valid call the unique required sign is computed directly
by evaluating the two fixed FP verifiers. It requires NO SAT or
witness search oracle. Different valid witnesses at the same
raw F demand the same sign, since the pair is disjoint.

Use standard efficient native parameter specialization and exact
own-code regeneration, as in G3422/R3597/A3206: choose one fixed
ordinary program template with binary d encoded as data,
regenerating its own literal legal native code E_d and actual
leading fields in time polynomial in log(d+2) or code size.
Generate the actual degree carrier D of length d in time poly(d).
Finite fixed native compiler overhead is polynomial in actual
runtime, data/register lengths; no nonstandard compiler theorem
is assumed. The template depends on the extracted finite source,
not on the current queried F. This is an external ordinary
construction using the prior efficient self-code interface.

Define E_d on actual raw input x as follows:

1. Regenerate own code/leading data and degree. Start evaluating
   W_1,...,W_r in order on this exact tuple and earlier supplied
   replies. For invalid challenge, assign fixed dummy fields
   (do not request or produce a physical terminal record).
2. For the current valid challenge (F_i,w_i) demand sign b_i
   obtained by actual witness verification. If its raw F_i=x,
   terminate with b_i immediately. Otherwise replay the exact
   same E_d on F_i, retain its entire actual first terminal
   history, form the genuine clipped clock and carrier fields,
   fill in the reply and proceed. Previous valid same-F calls
   can reuse their physical record; previous exact invalid
   pairs reuse dummy. The unused assignment field is fixed.
3. If no valid matching query occurs, terminate with a fixed
   arbitrary default sign. No label guarantee is made outside
   the promised calls in this finite trajectory.

There is no infinite recursion or forward reference. On a
valid challenge at chronological index i, replay on its raw
input stops at its first **valid** occurrence j≤i, and can only
replay other inputs at strictly earlier indices than j. To see
this rigorously, sequentially construct the common source
trajectory by induction on i. Each earlier response is already
defined. A run on F_i reconstructs the same earlier trajectory:
for every previous valid nonmatching call it invokes a run
with strictly smaller first-match index, which by induction
produces precisely its earlier actual record; invalid calls
produce dummy. If it already matches F_i at an earlier valid
call, the sign is identical by disjointness. Otherwise it
reaches current valid call and returns its actual label.
Thus the actual run generating receipt_i exists, is unique,
and satisfies both open implications. Repeated input keys
with valid claims have identical first records; repeated exact
challenge pairs get identical whole replies. Extend this
finite table to arbitrary Skolem functions; all used instances
are thereby true together, contrary to inconsistency.

Physical payment: for i=1, source candidate code/degree input
length is poly(d); W_1, verifier and own-code regeneration
cost poly(d). Inductively earlier full native receipts have
physical length polynomial in d, since terminal elapsed and
input physical size are polynomial in d, and the historical
full rectangular trace plus actual clipped clock
(d+1)(t+1)+1 have polynomial length in those quantities.
Reconstructing earlier replies recursively at strictly smaller
indices introduces only a fixed finite branching/depth overhead.
W_i may inspect ALL earlier physical bits; its fixed polynomial
work/output length is still polynomial in d, by induction.
There is one standard k and C, depending on the finite source,
with every reached valid first-match elapsed ≤C(d+2)^k.
For all sufficiently large ordinary d, this is ≤2^d≤(n+2)^d.
Every actual reached valid receipt is timely, and can be packed
and verified with real clock rows. No evaluation of a gigantic
nominal cap, no compact random-access trace, no loss of raw-key
identity, no unproved source normalization. On arbitrary other
standard inputs E_d can also reconstruct the finite trajectory
and default, so it is actually total in this external construction;
this does not repair the different full-totality Herbrand source,
which may request an unlabeled trace before a later label for
that same input. Its earlier sign would then have to be fixed
prematurely. The arbitrary-source theorem is for the stated
promise formula, not that different source.

## 2. Recognized assumptions supply fixed hard pairs

(a) Under P≠UP, fix one L∈UP\P and one standard unambiguous
NP machine for L. Give its accepting computation a canonical
fixed polynomial bit width m(n), padded uniquely (one accepting
path implies one encoded transcript after fixing deterministic
encoding conventions). Define A_b on public input (y,j), with
valid j<m(|y|), by existence of that accepting computation with
bit j=b. Both are NP, disjoint by unambiguity; no requirement
that either covers inputs for y∉L. A total polynomial separator
on (y,j) for all j supplies a candidate accepting transcript in
poly(n); verify it by the fixed UP verifier. On y∈L it is exact;
on y∉L no valid transcript exists. Thus it decides L, a
contradiction. This is ordinary disjoint NP-pair P-inseparability
from a standard class separation (not known from P≠NP alone).
The same implication follows from P≠NP∩coNP by using (L,¬L)
for L in that difference, if that separate premise is preferred.

(b) If f is a fixed ordinary injective one-way function (e.g.
one-way permutation), take A_b on (1^n,y,j) with 0≤j<n to mean
there exists x∈{0,1}^n, f(x)=y and x_j=b. Disjointness from
injectivity at each seed length, NP verification straightforward.
An ordinary total P separator recovers the entire genuine x for
every y in the image at each n by n bit queries, an FP inverter.
This contradicts even ordinary uniform one-wayness; no strong
nonuniform or stretched-exponential security or hardcore-bit
lemma needed. Generic many-to-one OWF alone does NOT establish
these pairs are disjoint. If one wants provable pair disjointness,
Krajíček–Pudlák's actual RSA provably-disjoint pair is an alternative
under their specified RSA hardness hypothesis (R2969); the
nonproof above uses standard disjointness, not an object-theory
proof of it. There is no implication to ordinary D from either.

## 3. Prior art and boundaries

Primary standard context: [Krajíček–Pudlák, Some Consequences of
Cryptographical Conjectures for S₂¹ and EF](https://www.sciencedirect.com/science/article/pii/S0890540197926742),
Information and Computation 140 (1998), proof-derived disjoint
NP pair and interpolation hardness; R2969 already used that
pair for a local normalization obstruction, not the above
arbitrary finite source theorem. [Glaßer–Selman–Zhang, Canonical
disjoint NP-pairs of propositional proof systems](https://www.sciencedirect.com/science/article/pii/S0304397506007031)
and standard interpolant literature treat P/P-poly separation as
a recognized proof-complexity question. Primary
[Krajíček–Pudlák–Takeuti, Bounded arithmetic and the polynomial
hierarchy](https://www.karlin.mff.cuni.cz/~krajicek/kpt.pdf),
1991, and [Jeřábek, variants of WPHP](https://users.math.cas.cz/~jerabek/papers/wphpvar.pdf)
for classical finite witnessing (see also earlier G3422).
G3325/ROOT3319 and Sazonov's weak-arithmetic SAT acceptance
results use positive witness-only source induction for a fixed
universal SAT witness finder; R3613 treats uniform false-NO
refuters. The first-match actual source method here is inherited;
no novelty claim for Herbrand, recursion theorem, UP bit-pair
reduction or disjoint-pair hardness. The new scope is the
arbitrary fixed disjoint-pair promise separator statement and
its conditional independence with recognized P≠UP/OWP premise.
A literature search found the classical disjoint-pair and
interpolation constructions, but not this exact operational
conditional independence theorem; priority not established.
No assertion that the result transfers to textbook unconditional
full machine totality or to S₂¹ without its extra witnessing
obligations. In particular stronger U_i can contain NP-oracle
terms; their arbitrary source evaluations are not ordinary
FP as required here. The original conventional P vs NP still
requires correct signs even at genuine negative queries without
pre-submitted negative certificates, and at SAT witnesses not
supplied before actual receipt. That gap remains.

## 4. Verified artifacts

PromiseLabel3629.lean: five clean Std finite semantic/arithmetic
checks (one free), valid same-key label consistency from disjoint
verifiers, first valid label correctness, append preservation, and
physical power budget. controls.py verifies the actual historical
five-work-tape native literal 32-state lookup trie of a toy fixed
3-bit permutation's bit pair. This is a finite lookup fixture,
not the arbitrary self-specialized compiler. 512 toy verifier
calls, 192 actual signed first terminal+clock checks, 96 invalid
witness dummy replies, 98 identical repeated records, 192
opposite-sign rejects, 7248 clock bits and 235584 trace bits;
source query index depends on prior physical receipt bytes.
No hardness claim for the toy permutation. External finite-source
proof and standard P≠UP/OWF reduction are mathematical proofs,
not machine-checked general complexity theory. No public push.

PromiseForm3629.lean additionally imports the actual G3542 map
sequence and literal `normTester` compiler, and G3614 checked
historical soundness. It constructs a literal Form 0 with 5 leading
existentials, 2 universal challenge words and 7 physical reply
fields, uses exactly the static legality, original clipped clock
and firstRecord/marked old bounded formulas (with no Val), and
checks exact substitution of the supplied label OpenFormula 2.
`atom_exact` and `bare_negative_excluded` both pass. The generic
`normTester_exact`/`bound_exact` inherited from G3534/G3542 apply
to these literal bounded components as before. We have NOT built
an arbitrary supplied NP-verifier-to-formed-code serializer: the
bare-language specialization is conditional on actual R₀,R₁ typed
formed testers, while the standard textbook LPV theorem uses its
usual symbols for all FP functions. This is two further clean
Lean endpoints (0 free), total seven (one free). The fixed-pair
statement does not imply nonproof of the existential claim that
there exists *some* P-inseparable pair, or independence of a
universal scheme over all pairs; quantifying pair codes internally
is another theorem.
