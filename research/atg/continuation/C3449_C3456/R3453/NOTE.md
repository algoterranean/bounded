# R3453: Fixed exhaustive machine defeats short exhibited counterexamples

**Status:** external standard-mathematical theorem using Buss's published
arbitrary-matrix witnessing theorem. The actual historical terminal and clock
formats are retained. A new standalone Lean kernel checks the logical
implications and a quantitative unary-name counting lemma. Native controls
exercise the preexisting actual 66-state exhaustive machine on legal raws.
No new bare classical PV1/S2/PA nonproof of unrestricted P!=NP.

## 1. Remove the sign witness and the self-reference

In the standard binary numeric presentation of the literal
PaperIOrdinaryVerifier.OrdinaryTDecFormula (R3445), set

    G(E,d,F) = (CT_+(E,d,F) ∧ Sat(F)) ∨ (CT_-(E,d,F) ∧ ¬Sat(F)),
    Legal(E,d) = ValidDecCode(E) ∧ d≥1,
    D = ∃E,d [Legal(E,d) ∧ ∀F (Marked(F) → G(E,d,F))],
    N_plain = ∀E,d ∃F [Legal(E,d) → Marked(F) ∧ ¬G(E,d,F)].

Here CT_v is the actual old firstRecord_v plus clockFormula, with
unrestricted existential record/rank/time/clock variables. Sat is
the actual old ordinary raw verifier, including the empty conjunction.
The binary presentation uses marked binary numeric words for old strings,
with ordinary numeric values for the old number variables; in particular
d has O(log(d+1)) binary input bits, rather than a carrier of length d.
This is an ordinary standard arithmetization of the literal matrix,
not a demonstrated intrinsic proof-equivalence between binary and old
length-carrier degree presentations. Existence of the fixed literal standard
solver and the exact standard native record/clock semantics are already
archived (PaperIOrdinaryUDecStandard, PaperIIPCMDecisionCounter,
PaperIOrdinaryVerifier.OrdinaryTDecFormula_sem and the standard bridge in
PaperIIBinarySharpSAT1071). We use an external conventional native
compiler for the support-efficient machine below, not a fresh Lean proof
of its totality.

Classically N_plain is exactly ¬D; the default existential F on invalid
E,d is harmless since the domain is nonempty. Intuitionistically only
N_plain→¬D is asserted. R3445's explicit-sign sentence implies N_plain
constructively, but the converse is not asserted. The theorem below
does not require decidability, in the object theory, of Legal(E,d), of
Sat, of CT, or of either disjunct in G.

**Uniform no-small-counterexample theorem.** Fix any ordinary deterministic
exhaustive SAT decider B, rejecting malformed raw words and deciding all
legal raw CNFs including the empty conjunction. Implement it in the
historical native machine model: there is one fixed legal finite code E_B;
an ordinary fixed standard algorithm is compiled into this tape model
using fixed polynomial simulation overhead. In particular there exist
fixed C,a with T_B(n)≤2^{C(n+1)^a} for every input of raw bit length n.
This is a deliberately loose bound; the support refinement below gives a
better bound and can also be obtained by a direct ordinary multitape
algorithm. For every fixed polynomial p, take standard d sufficiently
large that C(p(log₂(d+1))+1)^a<d. For every F with raw bit length
n≤p(log₂(d+1)), the elapsed T_B(n)<2^d≤(n+2)^d. The actual first terminal
and clipped clock exist as finite marked physical words, with the true
sign. For malformed raws the algorithm rejects, and no Val exists.
For each marked F in this short range, G(E_B,d,F) is therefore true.

Consequently **no** function, even noncomputable, can supply witnesses F
for N_plain(E,d) whose lengths are bounded by a fixed polynomial in
the combined binary input lengths of E,d: simply take E=E_B and d
arbitrarily large. Even nondeterministic or arbitrary oracle witnessing
with polynomial output length is impossible. The proof does not require
a sign witness, a self-referential program, or runtime analysis of any
hypothetical witness algorithm. The decisive fact is its output length,
not its complexity of computing the output.

This argument pays only *actual elapsed* and the existence of its physical
firstRecord and clipped clock, not a full cap of (n+2)^d. The clock can be
very long (at least d rows); no efficient teacher reply claim is made.
The actual clock is built in the standard metatheory, not assumed in an
arbitrary model.

**Corollary (intuitionistic all-level independence).** Buss (1986),
*The Polynomial Hierarchy and Intuitionistic Bounded Arithmetic*,
Theorem 2 and immediate corollary (p.4 of the author's PDF) states
arbitrary-matrix existential fulfilment for IS₂^i by functions of the
corresponding polynomial-hierarchy level. In particular every fixed i
gives polynomial output-length witnesses to a proved ∀x∃y A(x,y), even
when A is unbounded. Use x=(E,bin d), y=F; pair encodings cost only a
polynomial factor. A proof of N_plain in any fixed IS₂^i would give
precisely the impossible witness bound above. Thus IS₂^i does not prove
N_plain, unconditionally. Any proof in the union IS₂ belongs to some
fixed finite level, so the whole intuitionistic union also cannot prove it.
If P!=NP, standard N_plain is true by the classical equivalence to the
ordinary standard literal negation D. Standard soundness gives
IS₂ ⊬ ¬N_plain, and also IS₂ ⊬ D. Hence **P!=NP implies independence
of N_plain from the full intuitionistic union IS₂**. This is an
unannotated exhibited counterexample sentence, not proof that the
intuitionistic literal ¬D itself is unprovable. There is no proof-level
replacement of ¬∀F by an exhibited ∃F in intuitionistic logic. Neither
classical S₂^i nor its union is covered by Buss's arbitrary-matrix
intuitionistic witnessing theorem.

## 2. Quantitative lower length bound from the actual raw syntax

Native raw literal tokens use a nonempty unary name run: name j≥0 has
j+1 repetitions of the name token, at three physical bits per token.
Let k be the number of distinct variable names in a legal raw CNF.
Order the distinct positive run lengths a_1<...<a_k, all at least 1.
Choose one occurrence of each (distinct occurrences are disjoint).
Then

    n ≥ 3 Σ a_i ≥ 3 k(k+1)/2.

Malformed raw words are rejected in polynomial time. For legal raw words
parse the whole input, extract the distinct names in a sorted table, and
enumerate exactly their k Boolean assignments, not all 2^maxName
assignments. Check each assignment on all occurrences using a standard
polynomial-time repeated scan. Because the raw encoding is fixed, the
actual ordinary multitape algorithm followed by a fixed polynomial-overhead
native compilation has elapsed bounded by C(n+2)^a 2^{c k} for fixed
C,a,c; it is unnecessary to assert linear overhead in the exponent.
For example, a direct implementation can reset all tape heads and use
at most polynomial(n) scans per assignment; a generic polynomial
simulation instead needs c≥1. Enlarge a≥1 to absorb C (since n+2≥2);
enlarge integer c≥1 likewise. Thus pick a fixed native code E_* with

    T_*(n) ≤ (n+2)^a 2^{c sqrt(2n/3)}.

For all sufficiently large positive ordinary d, put
L=floor(log₂ d), B(d)=floor(d/c)^2 L². If n≤(d/c)^2 then c k ≤d.
For n≥2, log₂(n+2)≥2 and d≥2a gives
c k≤(d−a)log₂(n+2). For n=0 or 1 there are no literal names and the
polynomial overhead suffices. In the second range
(d/c)^2<n≤B(d), c k ≤d L (weaker than actual 0.817 factor);
log₂(n+2)>2(log₂ d−log₂ c), which for all sufficiently large d
satisfies (d−a)log₂(n+2)≥d L. In both ranges

    T_*(n) ≤ (n+2)^a 2^{c k} ≤ (n+2)^d.

Therefore **every** marked counterexample F to E_* at ordinary
degree d must have raw bit length > B(d)=Ω(d² log² d), whether witness
selection is computable or not. Binary degree bit length ℓ gives
Ω(2^{2ℓ}ℓ²) physical candidate length (uniform constants on a fixed
code). With unary degree carrier this still excludes every O(d²)
witness bound, and more generally any o(d² log² d) bound; it does not
exclude every fixed polynomial bound in unary d. A binary theorem is
not an intrinsic unary theorem.

This quantitative bound is encoding-specific to the historical unary-name
grammar. For a reasonable other raw SAT representation, the weaker
binary conclusion still holds whenever a fixed exhaustive SAT solver
has T(n)≤2^{poly(n)}; the polynomial output bound of intuitionistic
witnessing is enough. It is not a SAT circuit lower bound. It holds
unconditionally, in either standard truth scenario (the set of
counterexamples can be empty).

The historical reserved native solver used in controls below enumerates a
full raw-length assignment counter, not just the k distinct names. Its
correctness on legal raws is already archived; the support-efficient
wrapper and its time bound are external conventional algorithm proofs,
not new verified native bytecode. The controls only exercise the
separate actual 66-state exhaustive code on legal words.

## 3. Exact classical proof-source implication and missing interface

In any sound proof system (classical or intuitionistic), if a proof of
N_plain supplies a standard uniform polynomial binary-input bound on the
outer F witness, the proof is impossible by Section 1. Witness algorithms,
unique witnesses, or provably correct legality tests are not needed:
even just an existential size majorant is contradicted. Section 2 makes
this stronger: an arbitrary effective or ineffective E_*-specific
majorant eventually below B(d) is already impossible.

For a hypothetical multiround extraction of a classical proof, the
following **conditional source restriction** is equally impossible.
Fix the standard E_* and d large. On the actual honest teacher branch,
all attempted raw counterexamples F_i have size ≤B(d). The teacher,
as a standard metatheoretic strategy, answers each marked attempt with
its genuinely correct sign and complete timely firstRecord, rank and
clock, plus actual satisfying witness on positive inputs; on negative
inputs all valuation challenges fail. Unmarked attempts fail the premise.
For a strategy whose win requires at least one actual failed local
G assertion on every teacher branch, this branch has no winning attempt.
This is a semantic size restriction on its reached candidates, not a
general KPT normalization or efficient teacher construction. A valid
winning extraction (if available for some classical proof) must have
a branch on E_* and large d exceeding B(d). The very first fixed
FP-in-binary-input term cannot do so. Long explicit records may enter
later terms and produce enormous raw inputs; their availability is not
excluded by the theorem.

Classical Parikh or bounded-existential witnessing is not applicable just
because the isolated leading quantifiers are ∀E,d∃F. The matrix contains
unbounded negative CT record/clock variables, and the conventional
internal d clock cannot in general be expressed with a polynomial
physical length envelope in its binary input. No proof that arbitrary
classical PV₁/S₂¹/PA derivations force a small witness bound is given.
Adding arbitrary true universal axioms does not supply arbitrary-matrix
intuitionistic witnessing for the classical theory. The main target
ordinary classical two-sided D independence under P!=NP alone is open.

## 4. Prior art and novelty

Buss's primary 1986 source
https://mathweb.ucsd.edu/~sbuss/ResearchWeb/intuitionisticBA/intuitionisticBA_OCR.pdf
(Theorem 2, arbitrary formula, and p.4 corollary) directly gives the needed
polynomial output length. His §7 discusses stronger uniform proof-level
witness graph questions, which are not needed here.
Chen–Li–Oliveira, *On the Unprovability of Circuit Size Bounds in
Intuitionistic S₂¹*, LMCS 21(3):26 (2025),
https://lmcs.episciences.org/16491 and https://arxiv.org/abs/2404.11841,
already connects intuitionistic witnessing and efficient refuter
impossibility for genuinely difficult circuit lower bounds. Our fixed
exhaustive solver argument is simpler and relies on varying numeric
exponent; it is not a new circuit-size lower bound or a strengthening
of their fixed-polynomial co-nondeterministic result. Historical R3437
and R3445 established sign-/witness-exhibited negative variants using
self-specialization. The new contribution is that neither sign extraction
nor self-reference is needed for this binary numeric presentation; any
small existential raw witness bound would itself violate the fixed honest
solver's ordinary runtime, with the explicit unary-name lower length
threshold. A focused primary-literature search found no claim of this
exact old literal matrix/representation formulation, but the
proof is a short direct consequence of established witnessing and
exhaustive computation, not a strong priority/novelty claim.

## 5. Reproducibility

Run the pinned Lean 4.26 compiler on ShortCounter3453.lean and Python
controls.py from the repo. The Lean module proves schematic logical
N_plain→¬D, classical converse, impossibility of a short existential
witness in a uniformly-good window, lower length of every counterexample,
and exact sorted unary-name cost inequalities. The upper time estimates
for the actual support-aware algorithm, standard binary translation,
and Buss witnessing application are mathematical proofs outside this
Lean file.

Native actual controls: one fixed 1,860,476-bit historical reserved
machine, 10 legal raws (9 YES, 1 NO), 310 actual Val comparisons, 2,563
elapsed steps total, 25,277,807 literal first-terminal bits, 9,928
actual clipped clock bits and 10 opposite-sign rejections. Distinct
name cost controls: 163 encoded raw conjunctions, 13,056 raw bits,
163 genuine Val. 265 sparse numeric binary-degree asymptotic-bound
cases; the large symbolic times are not materialized as physical traces.

Final kernel replay: seven printed principal axiom checks, two
axiom-free; remaining use only ordinary propext, Quot.sound and in
the classical converse Classical.choice. No sorryAx. All seven are
standalone schematic/finite arithmetic endpoints, not a kernel
formalization of intuitionistic meta-witnessing or the native compiler.
