# R3461 — Actual formed PV length profiles constrain classical Herbrand sources

**New verified component:** exact two-level pointwise length-profile
compiler for the actual archived BinaryPVFormation.Code/Term evaluation,
including unrestricted notation recursion with its actual declared cap.
It is not a normalization theorem for every proof. The result is
independent of P!=NP; the application is an external restricted
classical proof-source obstruction, not a full classical independence
theorem. R3453's binary-numeric degree intuitionistic nonproof remains
separate.

## 1. Actual syntax, exact certified polynomial envelope

For a natural numeric word x (the marked physical word is interpreted
with final highest marker bit), put |x|=Nat.size(x). Fix two input classes:

  * Short with budget b: |x|≤b.
  * Long with budget b: ||x||≤b, i.e. binary length of its bitlength.

Both budgets will be polynomial in the short original binary parameter
length ℓ. Long can be exponentially larger in physical length. No claim
that a Long word is compressible, efficiently indexable or low-entropy.

A profile (long,b) is interpreted by either bound. Compile one fixed
formed Code/Term syntactically, substituting the profiles for its
argument profiles, as follows.

  * zero: (Short,0); variable: its input profile.
  * succ: preserve tag, b+1.
  * add, mul, smash: OR tags, budget a+b+ab+4. A short argument upgrades
    to long safely because ||x||≤|x|.
  * len: (Short,b) from either tag. Exactly ||x|| is the new output
    length; on short inputs it is ≤|x|.
  * msp(x,k)=x/2^k: copy x's profile, ignoring k's tag and budget,
    since its output is bounded by x.
  * composition: substitute whole subterm profiles into the code.
  * actual notation recursion Code.notation g h0 h1 b: use **only**
    the profile of the actual bound code b on the same input. The
    base and recursive steps are arbitrary formed codes, since the
    archived notation_bound proves the final actual result ≤evalCode b.
    In particular a body can inspect every digit of a massive word,
    perform arbitrary FP work on it, even create a huge proposed next
    state, and the literal zero completion keeps the output within cap.

These are actual BinaryPVCut.size_succ_bound, size_add_bound,
size_mul_bound, size_self_le, msp, smash and BinaryPVFormation.notation_bound;
no resource model substitution. The short and double-log inequalities
follow from ordinary Nat.size monotonicity and the cited actual bounds.
For smash, |smash(x,y)|=|x||y|+1, giving the short budget immediately,
and ||smash(x,y)||≤||x||+||y||+1 by the size-product and successor bounds.

**Checked theorem.** For every actual Code c, Term t, every numeric
argument vector x and profile vector p whose bounds are true on x,
codeProf_sound and termProf_sound prove that actual evalCode/evalTerm
has the inferred profile. This is ordinary standard pointwise
semantics, not a new proof within object PV of its own evaluator.
Furthermore codePoly/termPoly compile explicit finite nonnegative
polynomial expressions in input budgets, with only constants,
variables,+,×; codePoly_exact/termPoly_exact prove the second projection
of the profile equals the ordinary evaluation of that expression.
codeTag_exact/termTag_exact prove the first projection is independent
of all actual budgets. The theorem static_short_polynomial explicitly
checks the tag using zero input budgets and extracts an actual
polynomial upper length bound for every evaluation on arbitrary
numeric x satisfying the input measures. This is a finite decidable
sufficient syntactic criterion; no testing or assumptions about
intermediate runtime/body behavior.

The resulting flag is conservative. Long does not entail a genuinely
long output, and a data-flow path classified long need not be a
semantic dependence. Conversely even a useful output produced by
reading every bit of the long receipt can be certified Short, so the
criterion is strictly more permissive in runtime/observation than a
normalization to a small random-access view. For example the actual
notation code with base0, h0(z,u)=z, h1(z,u)=msp(1,z), and cap1 computes
full-word parity with a short profile. It is not a claim every
arbitrary algorithm compressing a long receipt has such an emitted cap.

## 2. Classical proof-source application, exact game and quantifiers

Define the ordinary **standard-equivalent supplied checker**
presentation with genuinely binary numeric degree d, legal fixed
native decision code E, marked F and actual old terminal/clock words.
Use A(E,d,F;v,t,Z,W) for a fixed ordinary FP predicate that checks
v∈{0,1}, the supplied actual firstRecord_v with its physical metadata
and the actual clipped clockFormula with exactly d+1 rows. Include
static rank/header data where needed as additional fields. The physical
verifier rejects inconsistent claimed dimensions before reading
row data; its time is polynomial in total explicitly supplied
word lengths, not polynomial in the value of d or t. The predicate
Val(F,w) is the actual raw verifier. Standard truth equivalence of
the checker and old literal formula uses the archived parsing,
firstRecord and clock semantics; a bare classical PV derivation
of equivalence for the intrinsic old syntax is not asserted.

With signed checker fields grouped only for notation, the
standard-equivalent D_chk is

  ∃E,d (Legal(E,d) ∧ ∀F ∃v,t,Z,W,w+ ∀w
    [¬Marked(F) ∨ (A(E,d,F;v,t,Z,W) ∧
      ((v=1 ∧ Val(F,w+)) ∨ (v=0 ∧ ¬Val(F,w))))]).

Positive w+ is the submitted genuine satisfying assignment, negative
uses the universal valuation challenge w. On positive F choose YES
with actual valuation; on negative F choose NO, w+ dummy, and no w
can pass Val. All legal code/rank checks are FP in explicit words
and separate numeric fields, so this chosen supplied presentation
has ordinary open matrix. This avoids confusing the positive-only
proof language with two-sided SAT. It is a standard natural
presentation rather than an established bare-proof-equivalence to
the historical intrinsic two-sorted D.

Classically the negation has outer prefix

  ∀E,d ∃F ∀j=(v,t,Z,W,w+) ∃w
    [¬Legal(E,d) ∨ (Marked(F) ∧ ¬(A ∧ ...))].

If T is a universal theory in actual formed LPV vocabulary with
the designated standard interpretation and proves this negative
sentence, first take E,d as fresh arbitrary parameter constants.
Then extend the language by fresh arbitrary **unary** function
symbols h_j(F), one for each individual universal reply field.
For these fixed parameters, substitute h_j on the candidate F
for the universal j tuple. This is valid because the symbols are
fresh; crucially freeze E,d before adding h, so nested calls
cannot change the teacher's code or degree. Ordinary Herbrand's
theorem for the resulting existential quantifier-free matrix
gives a finite disjunction of substituted open matrices with
candidate F_i and final w_i terms in the extended language.
The parameter constants remain arbitrary across evaluations
at standard d. This is the general Herbrand argument for the
extra alternation, not invocation of the ordinary KPT ∀∃∀
theorem outside its scope. Nested calls to h occur only through
a fixed finite syntactic expression tree (DAG sharing is harmless). Arbitrary h interpretations must
make at least one of the disjuncts true in every standard expansion
of T. A universal FP theory's axioms are true in the selected
standard model. If the proof or language is not universal, this
extraction requires additional justification; in particular no
arbitrary higher S₂ witnessing theorem for this unbounded prefix
is invoked.

Consider R3453's fixed honest exhaustive native decider E_B.
For an arbitrary legal marked F of length n the ordinary runtime
is ≤2^{poly(n+1)}. For any n≤poly(ℓ), ℓ=|bin d|, d sufficiently
large, E_B is timely, satisfies the true sign, and has actual
firstRecord, static rank and clipped clock. Define a coherent
standard interpretation of every h_j by these canonical true
fields when timely, using lexicographically least standard
witness when positive, and dummy on non-timely/unmarked F.
The h_j need not be computable efficiently. On every short queried
F, the returned numeric v,t and n,q,b are Short: |t|≤poly(n).
Static rank/code fields are fixed finite constants, and any actual
witness w+ may be chosen with length ≤poly(n) by the raw grammar.
The two physical words Z,W are Long: actual trace length is
polynomial in actual elapsed t,n and fixed q, and clock length is
exactly (d+1)(t+1)+1, hence both double-log lengths ≤poly(ℓ).
If tuple packing is unavoidable, tag the whole tuple Long;
declassifying a projection would need the same actual bound.

**Finite checked-source obstruction.** Treat E_B,d and all
fixed original constants as Short, and each h_j output as Short
or Long according to the preceding list, *after verifying its
F argument is Short*. In each fixed candidate term F_i,
replace nested h calls by labelled inputs in topological order,
and use the verified actual formed term profile on each intervening
subterm. Require every queried F argument inside the candidate
term tree (including earlier student terms inlined as needed) to
have inferred Short, and the final candidate F_i itself Short.
There is no requirement that the final w_i term output be Short;
nor need one classify calls to h occurring exclusively in w_i:
the matrix is false for **every** w_i on a correct truthful F.
Any dynamic branch in a formed non-oracle code remains inside its
actual Code semantics and its cap; fresh h symbols cannot be hidden
in that code unless the extended oracle source semantics is supplied.
This is a restriction on literal finite first-order term sources
using standard formed LPV operators between oracle calls.

Then by finite composition of the actual polynomial profile
bounds, all visited F arguments and all F_i have physical length
poly(ℓ). This is a fixed polynomial for this source, independent of d.
Each queried reply is canonical and indeed has its assigned profile
on all sufficiently large standard d (choose a single d after
taking the maximum of the finitely many polynomials).
Hence the matrix for every F_i is false in the standard expansion:
if unmarked, it fails immediately; if marked, the actual witnessed
YES or genuine NO and timely receipt make G true for every w.
Legal(E_B,d) also holds. Contradiction to the alleged Herbrand
disjunction. The teacher is coherent even when different term
occurrences query identical raw F, since its interpretation was
fixed once. No need produce or compress the entire stage history
in polynomial time in ℓ.

**Consequences and limits.** Any such genuine winning extracted
source must have at least one candidate or nested candidate-query
term classified Long, i.e. a syntactic path from a wide receipt
through length-preserving/length-increasing operations, including
the selected notation bound, not erased by len, or discarded by
msp second input. Such a path is necessary for the syntactic
criterion to fail, not necessarily an actual semantic dependency
because the flag overapproximates. The theorem handles arbitrary
full-history computations under a proven short cap, stronger than
assuming compact random access/running time. It is still only a
class of Herbrand proof sources; an arbitrary proof can employ
a long notation cap or concatenate wide objects. The explicit
long-cap raw fixture below demonstrates that wide paths can produce
legal raws rather than only malformed data. No reason from P!=NP
alone is known to transform all actual proving sources into this
class. Applying Parikh directly to the unbounded CT/clock quantifiers
is invalid; the general classical problem remains open.

## 3. Prior art and novelty calibration

Krajíček's *Proof Complexity*, §12.2 Herbrand's theorem and
Corollary 12.2.4 (KPT), author's PDF
https://msekce.karlin.mff.cuni.cz/~krajicek/sec-12-2.pdf
explicitly gives fresh Herbrand-function and universal theory
witnessing language. Cook–Krajíček's proof/advice paper
https://www1.karlin.mff.cuni.cz/~krajicek/steve.pdf gives ordinary
finite adaptive KPT terms for the quantifier-free ∀∃∀ case.
Krajíček–Pudlák–Takeuti original
https://users.math.cas.cz/~pudlak/KPT.pdf discusses witnessing in
bounded arithmetic, which does not authorize arbitrary unbounded
S₂ or PA here. The familiar generic size estimates and bounded
notation recursion are standard Cobham PV, and encoded polynomial
majorant computation alone is not novel.

Project R3333 previously normalized *compact-observation* actual
proof sources with elapsed/clock metadata and fixed sign paths in
unary h, obtaining a runtime-bound contradiction using a watchdog.
R3389 showed that physically full receipt computations cannot
generically be replaced by short feasible random-access views
under P!=NP. This is different: output size is the only budget,
even if full history is read, and the restriction is inferred
on actual formed code by a kernel-checked length-tag compiler.
It is not a reduction to compact observer runtime and does not
conflict with prior counterexamples. R3453 already proved the
binary-numeric no-short-counterexample theorem and generic semantic
short-branch barrier. The new result makes that condition a
concrete check on a substantial recursively formed source family,
not a proof of arbitrary source applicability or a priority claim.

## 4. Verification

LengthTaint3461.lean imports actual checked BinaryPVFormation,
using archive and pinned Mathlib/Lean 4.26. Fourteen clean printed
principal axiom checks, zero axiom-free, ordinary foundations only
(propext/Quot.sound/Classical.choice as emitted). No sorryAx.
The compiled poly/tag expressions, semantic inequalities and actual
pointwise term bound are kernel-checked; the finite Herbrand source
application and standard teacher size/rank/clock estimate are external.

controls.py is an independent finite transcription of actual Code
and Term constructors. For actual literal historical firstRecord
and clock words, it evaluates full-word parity through notation
recursion (actual short cap1), and long prefix proposals with
literal zero-completion under cap1. All words are actual marked
bitstrings constructed by packed_q and checked by the historical
Python checker, not fabricated lengths. The small truth-signed
native code is specialized per fixture, not the globally honest
E_B solver itself. It tests the profile compiler, not source
extraction. The additional actual long-cap notation produces a
marked CNF containing one six-bit empty-clause raw token pair per
input digit; its declared bound smash(prefix,128) grows with the
physical clock. This output is syntactically legal, albeit
trivially UNSAT, and demonstrates escape through a long cap,
not genuine failure of E_B. Counts in controls.log are exact.

Final native controls: 55 actual truth-signed firstRecord/clock pairs,
5,401 trace bits, 20,545 clock bits; 825 actual formed-profile cases,
605 Short/220 Long, 25,946 full physical parity digit steps and same
number of zero-completion body steps, 123,325 bits of syntactically
legal long-cap empty-clause raws; 56 fixed finite chronological
polynomial-profile controls. All pass.
