# R3525 — External review of R3517; ambient-circuit witness closure and an exact pair refuter

## 1. Critical review of the R3517 theorem

R3517's conditional application remains mathematically valid with its
stated language and representation assumptions. Let U denote all true
universal closures of ordinary PV-open formulas in the binary
number-sort language. A model of U with cofinally many lengths having
correct internally coded SAT decision circuits (no fixed size
assumption necessary) satisfies full T₂.

The critical checks are:

1. Correctness is for all marked raw CNF numbers F of bitlength at most
   a paid represented m, zero-padded to m circuit inputs. The numeric
   leading-zero padding preserves the marked formula. This is a fixed
   ordinary NP-complete language. It is not enough to assume good
   circuits at arbitrarily sparse exact lengths of an inconvenient
   unpaddable representation and silently identify them.
2. Pointwise polynomial-time witness lift AND projection for each fixed
   open-checker Cook reduction are universal-open truths, so arbitrary
   models of U satisfy both directions. A bare standard semantic
   Cook equivalence would not suffice.
3. Local compilation of a fixed bounded formula proceeds on actual
   represented boxes. At each Boolean combination or bounded
   quantifier, the prior advice parameters have already been chosen.
   A subsequent circuit is chosen on a cofinal length larger than the
   *actual physical length bound* of the next Cook query. No circuit
   must decide SAT about itself at its own length. Polynomially
   syndetic good lengths are not necessary for this model argument.
4. A further such circuit handles prefix existence for a bounded
   minimization. The FP binary search law from R3517 holds for ALL
   Boolean response functions computed by the fixed PV evaluator
   with arbitrary supplied circuit parameters, conditional only on
   endpoint bits. The universal closure is a true open axiom of U.
   Thus it does not presume induction inside the model, or a
   nonstandard truth-table allocation. The two adjacent prefix answers
   imply an actual least witness.
5. The least number principle for every bounded formula entails all
   bounded induction instances by discrete predecessor, and the
   ordinary basic universal axioms are in U.
6. R3509's single root-or-factor theorem Phi_F is T₂²-provable
   (Jeřábek's 2007 Legendre-symbol proof using iWPHP); under classical
   uniform randomized factoring hardness it is not provable in
   S₂¹+sWPHP+U by Wilkie witnessing, moving the finite true-open
   assumptions into impossible violating-witness alternatives.
   Completeness gives a particular model omitting Phi_F. By the
   preceding argument this *same model* satisfies every standard
   exterior-degree almost-everywhere decision-SAT circuit lower
   assertion for the fixed padded language, plus AM's PSPACE/EXP
   schemes by their Theorem 6.5. This is not a standard-model lower
   bound and not the unprovability of a conventional negative D.

Primary comparisons: Cook–Krajíček (JSL 2007), §2 equations (2)–(4)
and Theorems 3.4–3.5,
https://www.karlin.mff.cuni.cz/~krajicek/steve.pdf ,
use ordinary through-length SAT correctness and prove bounded-theory
collapse consequences from provable circuit upper bounds.
Zambella (JSL 1996) §4.2,
https://dare.uva.nl/id/1bd2aec4-712a-41ec-844c-9476e1b497fc ,
develops advice-induced collapse of bounded arithmetic. Thus the
mechanism is close classical prior art, not a priority claim.
Bydžovský–Krajíček–Oliveira (LMCS 2020) Theorem 1.1(b),
https://arxiv.org/abs/1905.12935 ,
already gives unconditional a.e. fixed-degree lower consistency
for suitable NP languages with S₂¹+true-open axioms. It does not
assert one fixed NP-complete language simultaneously defeating all
standard exterior degrees. Atserias–Müller Apr2026
https://arxiv.org/html/2604.25251v1 , §7
explicitly states the central NP consistency question and gives
different conditional results using a PH/PSPACE oracle-class
separation. R3517's uniform factoring premise is materially
distinguished from assuming nonuniform factoring hardness, which
already implies standard NP nonuniform lower bounds by self-reduction.
No priority claim for the conditional application without a fuller
literature review.

## 2. The new ambient-substructure theorem

Let A⊆B be one-number-sort PV structures, both models of U, and
A an LPV substructure (closed under all named FP functions, open
truth absolute). A need NOT be an initial segment of B and need
NOT be closed under arbitrary witness selection. For represented
m in A, C in A, use the same actual Good(C,m) predicate as R3517.
Distinguish three notions:

* Internal correctness: A models Good(C,m).
* A-local ambient correctness: for every F in A with |F|≤m,
  C(F)=1 iff B models SAT(F), where evaluation uses the A marker
  and C. Only formula codes in A are considered.
* Full ambient correctness: B models Good(C,m). This includes
  all B formula codes through m, whether or not in A.

Each occurrence of "cofinal in A lengths" below means every
represented A length has a larger represented marker m in A
with the indicated circuit C in A. There is no upper bound on
C's size; a standard fixed polynomial degree only strengthens
the hypothesis.

**Theorem A.** If A contains cofinally many A-local ambient-correct
SAT circuits, then A is Σ₁ᵇ-elementary in B. It is not necessary
that the circuits answer any formulas outside A.

Proof: let a,u in A and R(a,x) an open PV predicate. Suppose B
has a witness x≤u for R. Cook query Enc(a,u,z) asks whether there
exists x≤u with x<z and R(a,x). The exact witness lift/projection
and uniform length majorants are true-universal open, valid in
both structures. Choose C and physical marker m in A after
a,u, large enough for every such Enc(a,u,z) with z≤u+1 in A.
The FP bit-evaluator f(z)=C(zeroPad(Enc(a,u,z),m)) is a fixed PV
term with parameters in A. For z∈A in range it equals ambient
B's prefix existential by hypothesis. In particular f(0)=0,
f(u+1)=1. Apply R3517's true-open binary edge identity to obtain
z=Boundary(f,0,u+1)∈A with z≤u, f(z)=0, f(z+1)=1. Successor
is in A. Both actual prefix-equivalences are ambient, so B has
a witness below z+1 but none below z. Discrete order implies
R(a,z). As R is open and z,a in A, it holds in A.
This proves downward bounded existential preservation for open
predicates; upward preservation is automatic. A sharply bounded
matrix can be turned into a PV term by a physically length-bounded
checker, with the usual true-open witness/length equivalences,
or separately packed into the strict Σ₁ᵇ Cook witness interface.
Thus the ordinary strict Σ₁ᵇ fragment is absolute, and its
standard definitional closure is absolute where the usual
PV graph translations are available.

**Theorem B.** If A contains cofinally many FULL ambient-correct
SAT circuits, then A is fully bounded-elementary in B.

Proof: for any fixed bounded formula phi(x,a), any A-paid box
x≤u, use R3517's bottom-up bounded-formula compilation IN B,
but choose every representing circuit and paid length from A.
All compiler majorants are available in A by FP closure; the
semantic equivalences now hold for every x in B's box, including
those not in A. All finite advice parameters belong to A.
For bounded existential quantification of an already compiled
open predicate on this B-box, use Theorem A's prefix extraction
to pull an actual witness into A. This provides the bounded
Tarski–Vaught condition for every bounded matrix (the equivalence
on B's box plus ordinary syntax induction ensures the matrix
is also true in A when evaluated at the pulled-back witness).
Apply the condition successively to establish all bounded formula
absoluteness. Equivalently do simultaneous external induction on
formula rank, using B-box compilation and the previous lower-rank
truth equivalence in the existential step. Negation exchanges
upward/downward, so universals follow.

In particular both theorems imply the respective circuit
correctness internally on all A formulas (for Theorem A this
uses Σ₁ᵇ elementarity). Thus **either cofinal hypothesis forces
A models T₂** by R3517. The stronger theorem gives more than
induction: exact bounded truth across the actual embedding.
Converse under availability: if A has cofinal INTERNALLY good
circuits and A≺_{Σ₁ᵇ}B, each such circuit is A-local ambient-good.
If A≺_b B, each such circuit is fully ambient-good, because
Good is a bounded formula with a represented marker and the
ordinary polynomial witness-width bounds. To spell this out:
formula-number quantification |F|≤m can be written as F≤v
for a represented all-ones m-bit v; witness quantification is
bounded by an FP smash/majorant term in F. Without the cofinal
availability hypothesis elementarity alone does not create circuits.

This is not an assertion that internal Good in A is automatically
ambient correct. In fact B may add witnesses to A formula codes.
It is also not an initial-cut hypothesis in disguise. All
structural assumptions are explicit. As in R3517, no object
metatheory completeness theorem is claimed in Lean.

## 3. Concrete single-circuit dichotomy and target-independent pair certificate

Suppose a,u∈A, A has NO x≤u satisfying open R(a,x), while B
has at least one such x. Such an embedding is available for the
R3509/R3517 omitted Phi_F witness: every model A of the true
universal theory of the standard LPV structure embeds in an
elementary extension (e.g. an ultrapower) of that standard
structure. The usual proof is compactness: any finite piece of
the quantifier-free diagram of A is realized in N, else its
universal negation is true in N and hence in A. Combine with
the elementary diagram of N (or its complete theory) and use
compactness. B then satisfies the true standard totality Phi_F.
The parameters a,u can include the actual modulus/residues and
the polynomial witness bound, with packed tags.

For any supplied candidate circuit C in A with physical input
length at least the query bound, prove a stronger concrete
negative dichotomy. The same FP procedure (independent of any
theory proof or A) forms actual prefix queries:

    F_z = Enc(a,u,z) for 0≤z≤u+1.
    b_z = Eval(C,zeroPad(F_z,m)).

1. If b_0=1, C has a false-positive on an explicit empty prefix.
2. Otherwise if b_{u+1}=0, C has a false-negative on the full
   prefix, because of the actual ambient witness. That witness
   may not be in A.
3. Otherwise binary edge returns z∈A with z≤u, b_z=0 and
   b_{z+1}=1. Open R(a,z) is false in A and B. Therefore the two
   prefix formulas F_z,F_{z+1} are *ambient equisatisfiable*,
   and C labels them oppositely.

The third branch has genuinely **proof-bearing witness transport**:
given a valuation of F_z, project its witness x, keep x and lift
it into F_{z+1}. Given a valuation of F_{z+1}, project x satisfying
x<z+1 and R(a,x), x≤u. Since not R(a,z), x≠z and hence x<z;
keep x and lift it to F_z. These are literal polynomial-time
maps attached to the fixed Cook compiler with a true open
conditional correctness identity. They work even when neither
formula has a witness in A. Thus checking the adjacent index,
not R(a,z), the compiler's exact matching formulas, and opposite
circuit labels suffices to certify the circuit's failure of
correctness on at least one formula. This certificate does NOT
select which formula is incorrectly answered or find its
satisfying assignment. Selecting the wrong member would require
additional ambient SAT information; the second branch also
cannot certify existence of the missing full-prefix witness
inside A. The first and adjacent-pair branch can be verified
by ordinary open identities alone.

The procedure has the following purely standard interpretation as
well, on an arbitrary input a and candidate C: either an empty/
full endpoint discrepancy, an actual R witness z, or an adjacent
pair with an explicit witness-preserving equivalence and opposite
labels. The full-prefix discrepancy is certified only if an R
witness is supplied or a relevant totality theorem is assumed.
This is not a uniform decision algorithm for R. It does not
enumerate all smaller x or all possible circuits. It physically
uses O(|u|) binary evaluations plus the fixed Cook encoders.

The model-theoretic conclusion is especially simple: a missing
witness in A, present in B, prevents even ONE A-local
ambient-correct C at a sufficiently large length depending only
on the fixed input and physical query majorant, irrespective
of any polynomial size exponent. Pair labels cannot be rescued
by extra circuit size if the circuit remains in A. This is a
source-specific refutation of local ambient correctness, not a
classification of arbitrary Herbrand winning strategies.

## 4. Why this still does not give ordinary negative-D nonproof

The true standard premise that factoring is classically randomized
hard implies P≠NP, so standard truth alone already rules out a
sound theory proving P=NP. Our structural theorem improves the
lower-bound *consistency* landscape (R3517), but attacks candidate
positive correct solvers. It does not give a model of **P=NP**
or a defeat of every finite proof source for **P≠NP**.

A global native solver D with an internally quantified degree
does not supply a PV term evaluating that solver on *all* prefix
queries: an arbitrary internal power bound is not a fixed FP
bound in the actual data. Even if D supplies an actual finite
record per input, without a common paid horizon/circuit for a
range one cannot automatically perform a binary loop with
all answers, or compress it into an ordinary PV term. Promoting
per-input actual totality to a uniform physical cap is exactly
the existing global collection/source problem. We do not replace
the ordinary D by a bounded-window target or an auxiliary
totality principle. The pair refuter only defeats a supplied
candidate circuit whose domain already includes the actual
queries; it doesn't ensure such a candidate exists or force a
general KPT proof term to produce this structured source.

Recent primary ROM work *TFNP in the Random Oracle Model*,
arXiv:2611.05308, https://arxiv.org/abs/2611.05308 ,
separates PWPP/PPA from PLS under public-coin reductions relative
to that model; it does NOT establish an unrelativized
PWPP⊄PLS assumption from ordinary factoring or one-way
functions. Thus while R3517 applied to a T₂-provable total task
outside unrelativized PLS would give NP lower consistency for
T₂¹+U by Buss–Krajíček witnessing, we do not market this stronger
theory as established from ordinary cryptographic hardness.
Likewise no conclusion from prior PH collapse implications
is presented as a new standard-premise D independence theorem.

## 5. Verified finite kernel and native controls

Pair3525 imports the actual previous Boundary3517. It checks
prefix-adjacent equivalence on a missing point, differing-label
error disjunction, local subset witness closure, exact omitted
boundary pair, and endpoint-or-pair classification. This is
an abstract Nat/kernel test of the logical core, not a Lean
model-theory proof in arbitrary PV structures, nor a generic
formal Cook–Levin compiler. The Python controls use actual
historical raw CNF parser/Val and finite explicit predicate/
label tables, materialized finite lookup behavior rather than
serialized arbitrary SAT circuit proofs. These validate exact
adjacent-prefix solution-set equality and discrepant labels.

Final native counts: 2,379 literal raw prefix formulas, 18,678
historical Val checks, 787,818 raw bits. Exhaustively 131,064
candidate label tables: 65,532 wrong-empty, 32,766 wrong-full,
16,314 equivalent/opposite-label adjacent pairs (12,339 both SAT,
3,975 both UNSAT), and 16,452 actual witness edges. Among the
equivalent pair cases, 1,928 have all visited in-range query
indices avoid the ambient witness set. These finite tables are
not claimed to form a genuine nonstandard PV substructure.
Five new Lean principal prints, all ordinary axioms, no sorryAx.
Five historical Boundary3517 dependency prints independently
replayed but not counted anew.
