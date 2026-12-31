# R3493 — Polynomial-round EF hardness source: a logarithmic-oracle
# uniform obstruction for Oliveira 5.15

**New conditional theorem (external).** Fix HJLM Assumption 2 at
its exponent k in a specified T extending PV. If ordinary S₂¹ proves
the fixed-polynomial EF lower-bound sentence Ψ_k, then there is a
family of genuine tautologies of polynomial size, constructible
uniformly in polynomial time with only O(log n) adaptive NP
**decision** queries (the particular construction also uses
only O(log n) bits of advice), whose EF proofs require superpolynomial size
on **all sufficiently large unary parameters**. The same consequence
holds if S₂¹ proves Oliveira's original Ψ_EF (Problem 5.15), by
specialization to the fixed k. The proof uses no hypothetical
efficient NP witness finder, EF lower bound, or NP=coNP. It does
use the explicitly speculative HJLM assumption. This is an
extension of R3429's constant-round result, not a resolution of
the open problem, and not conventional P vs NP independence.

## 1. Exact targets, primary literature, and extraction

Oliveira, *Meta-Mathematics of Computational Complexity Theory*,
https://arxiv.org/html/2504.04416v1 §5.2.2, Thm5.13 and Problems
5.14–5.15, considers

    Ψ_EF := ∀x ∃φ≥x [Taut(φ) ∧ no EF proof π of φ
                         has physical length ≤ |φ|#|φ|].

Here φ is a legal propositional formula, # is smash on the two
length numbers, and the displayed cap is superpolynomial in
|φ|. Let Ψ_k use the fixed exterior integer cap |φ|^k. The
negative witness for Taut is an actual falsifying assignment;
the negative witness for EF-LB_k is an actual syntactically
valid EF proof π at the cap. We fix the same ordinary EF proof system and physical formula/proof
size convention in Ψ_k and HJLM Def4.27; if translating one published
syntax to another, fixed-degree k requires the corresponding explicit
polynomial exponent comparison, not merely standard truth equivalence.
We keep both kinds of teacher reply and correct guard handling. This is the original
ordinary formulation, not a new unary hull or receipt marker.
For every fixed k the actual smash cap dominates |φ|^k once
|φ| is sufficiently large: m^k≤2^{k|m|}≤2^{|m|²}=m#m
at |m|≥k, using the ordinary bitlength/smash identity. The
fixed-k comparison is elementary bounded arithmetic; shifting
the input threshold x to a larger fixed numeral as needed
gives Ψ_EF→Ψ_k in ordinary S₂¹. We do not apply a bounded
witnessing theorem directly to the unbounded superpoly proof
quantifier of Ψ_EF.

Let B_k(x,φ,a) be the ordinary polynomial-time checker from
R3429 for a genuine reply: violated grammar/order guard, a
falsifying assignment, or an actual checked EF proof of φ at
cap |φ|^k. Fields are explicitly bounded polynomially in
|x|+|φ|+2, with a fixed canonical framing and padding. Then
Ψ_k is ∀x∃φ∀a ¬B_k(x,φ,a) with the inner witness quantifier
bounded by an ordinary fixed term in x,φ. By Parikh for
bounded arithmetic, an S₂¹ proof gives a fixed polynomial
bound on candidate physical length in |x|. More precisely one
applies the theorem to the now bounded matrix and takes a
term bounding φ; because the fixed inner witness bound is
polynomial in |x|+|φ|, all candidate and reply words have
a common polynomial physical cap. Terms and bounds are
fixed by the proof, not chosen per input. No Parikh applied
to the unbounded superpoly Ψ_EF.

Use Ježil–Tsintsilidas, *Parallelism and Adaptivity in
Student-Teacher Witnessing*, arXiv:2602.19934v1,
https://arxiv.org/html/2602.19934v1 Thm1.8 (i=0; original
Buss–Krajíček/Pollett references there). It gives a deterministic
polynomial-time student for this S₂¹ ∀∃∀ bounded-reply
consequence, with a polynomial number of sequential teacher
queries; the teacher may return any genuine counterexample
or confirm correctness. Restrict to x(n) = an all-ones
n-bit integer. Thus φ≥x(n) ensures |φ|≥n. We may represent
the student as a fixed FP causal candidate function
A(n,a_1,...,a_j) on explicit padded reply tuples. Replay
the student on the given history, ignoring actions after
its polynomial time budget, and treat a final proposed
output as one additional query. In a genuine history with
no confirmation, even an early stop must output a correct
answer by the winning guarantee. Hence it has no legitimate
counterexample either. The winning student and its polynomial
time/round bounds give an exterior polynomial q(n)≥1
for which no sequence of q(n) consecutive genuine replies
can exist. Bounds may be enlarged to handle malformed inputs
and conventions. We do not assert these semantic winning
conditions provable in PV; only the standard student and
the actual FP checking relations are used in the certificate
soundness below. A generic polynomial-round result is not
the constant-round KPT theorem.

## 2. Maximal prefix is obtainable by LOG decision queries

Let Reach(n,j,a) mean that a is an explicit length-j
tuple of consecutive genuine replies. Recompute each original
candidate using the fixed student and preceding raw tuple;
apply B_k. Use one polynomial-sized padded transcript array,
with j≤q(n); the same bound covers all slots. This is FP.
Define R(n,j) := ∃a Reach(n,j,a), an NP decision predicate.
R(n,0) true, R(n,q(n)) false. Dropping the last actual
reply preserves Reach, so R is downward closed in j.
Let j(n)=max{j:R(n,j)}, always 0≤j(n)<q(n).

Compute j(n) by ordinary binary search with actual R-oracle
queries for the middle index. This uses ≤ceil(log₂ q(n))
queries on polynomial-size instances, so O(log n)
adaptive NP **decision** queries. It does not find a maximal
tuple; existence is enough. In particular no unbounded
adaptive NP search or polynomial witness construction is
assumed. Since j(n) itself has O(log n) bits, supplying that
integer as correct nonuniform advice also suffices for all
later generation. Every actual genuine j(n)-tuple yields a
candidate φ=A(n,a) which is legal, ≥x(n), tautological and
has no actual EF proof of length≤|φ|^k. Otherwise append
the corresponding genuine bounded response, contradicting
maximality. The cut index can vary at every n. This is the
main distinction from R3429's constant round cutoff
selected along an infinite parameter set.

## 3. Uniform hard-prefix formula list and provable certificate

Make one ordinary polynomial-time uniform list Γ_{n,j},
1≤j≤q(n), of explicit propositional formulas with

    Γ_{n,j} is tautological iff no a satisfies Reach(n,j,a).

Use the actual ordinary Cook circuit of the deterministic
FP checker on padded tuples of a fixed polynomial length
and the unary input n and candidate index j. The negation of
the conjunction of each explicit gate-equation plus an
accepting output is a formula in both tuple and gate variables.
Any accepted tuple has an explicitly computable falsifying
gate assignment, and a falsifying gate assignment forces
the actual checker accepts. Add n explicit tautological
conjuncts if needed to guarantee |Γ_{n,j}|≥n, keeping all
sizes and construction times uniformly polynomial in n.
This is a standard Cook representation, not an arbitrary
opaque gate equivalence claim. Γ_n:=Γ_{n,j(n)+1} is therefore
a genuine tautology at every n, of polynomial size and at
least n, with the exact O(log n)-NP-decision / O(log n)-advice
uniformity of §2.

We need actual **object-provable certificate soundness**, not
merely a standard semantic assertion. The prefix checker
can be expressed with explicit padded slots and the bounded
conjunction of the local FP queries of B_k; write the
Boolean conjunction in the same slot order. Store the
reverse list (last response first) if using recursive
validation: adjoining one last response is exactly one
more local check and the old validation on the unchanged
prefix. A clock-bounded replay function of the fixed student
is FP; its *mathematical winning property* is not assumed
provable. For the syntactic append implication only the
literal evaluation of that function on the same prefix is
used. The ordinary PV proof uses sharply bounded slot
indices over the paid explicit array and the exact
append/projection identities: each earlier slot and its
prefix are unchanged; the new slot is checked by B_k.
Equivalently compute a conjunction of explicit local
checks by bounded notation recursion. The clause
Reach(n,j,a) and B_k(x(n),A(n,a),b) imply
Reach(n,j+1,a·b) uses only these identities, not any
induction on the hypothetical student's success. The fixed
ordinary Cook representation has the corresponding
PV-provable assignment construction: on an accepting
tuple compute all gates, and append the n known padding
tautologies. These are standard PV/EF translation and
reflection interfaces (Cook 1975; Oliveira survey,
proof of Thm5.4 and Lemma5.9). We use them externally for
the chosen fixed syntactic checker, not a claim the
specific variable-round student or compiler from an
arbitrary original proof has been encoded in Lean.
Prefix3493.lean verifies the literal append/monotonicity
sublemma and actual native Val/ER terminal exclusion on
a reversed tuple separately.

Now fix some exterior integer C≥1. Suppose there are
infinitely many n for which Γ_n has an actual EF proof π
with physical length≤(|Γ_n|+2)^C. Construct the following
ordinary NP verifier V_C(φ,τ). The certificate is a padded
tuple containing:
  * unary n and integer j<q(n);
  * actual genuine length-j prefix a of counterexample
    replies, checked by Reach(n,j,a);
  * actual formula φ=A(n,a), legal and φ≥x(n);
  * actual syntactically checked EF proof π concluding the
    **exact** Γ_{n,j+1}, at cap (|Γ_{n,j+1}|+2)^C.

Every field is checked. Since |φ|≥n and q,prefix,formula
generator are fixed polynomial in n, a single polynomial
q_C(|φ|) bounds the certificate length; include a fixed
exact padding convention. V_C is an ordinary NP verifier
with no oracle. It does not check j=j(n) or assume any
semantic cutoff. Its soundness is provable in ordinary
PV using the standard EF reflection and exact append/
Cook identities just described: assume V_C acceptance
and any genuine EF proof of φ at cap |φ|^k. Encode that
proof as a B_k response and append it to the exact verified
prefix. The checker then accepts a tuple for j+1. Compute
its actual falsifying gate assignment to Γ_{n,j+1}; this
contradicts the supplied verified EF proof by PV-provable
EF soundness. The same argument with an actual falsifying
assignment to φ proves Taut if desired. In particular
PV⊢ V_C(φ,τ)→EF-LB_k(φ). No semantic assertion about maximal
prefix or correctness of the winning proof appears in this
object soundness argument.

Take the precise Hsieh–Jain–Li–Mathialagan,
*SNARGs for NP from Unprovability of Mathematical Theorems*,
ECCC TR26-098, https://eccc.weizmann.ac.il/report/2026/098/download/,
§4.5 Def4.27 and Assumption2. For a specified T⊇PV and fixed
k it excludes any polynomial-certificate verifier with both
(a) infinitely many genuine tautologies hard for EF cap
|φ|^k with accepting certificates, and (b) T-provable global
implication V→EF-LB_k. Their paper instantiates Assumption2
in T=APC1[BPP,LWE,SXDH] in Assumption3. We neither assume that
T equals S₂¹ nor replace proof soundness by standard truth.

At each of the infinitely many hypothesized n, choose j=j(n)
and any existing genuine maximal tuple a. By §2 its output
φ is a genuine EF-hard tautology, and the assumed π gives
an accepting certificate for V_C. Since |φ|≥n these form
infinitely many distinct tautologies. Since the above
soundness is PV-provable (by the standard fixed syntactic
checker/EF interface), it is T-provable. This contradicts
HJLM Assumption2. For each fixed C, Γ_n therefore has no
EF proof of length≤(|Γ_n|+2)^C for all sufficiently large n.
The same family Γ_n is chosen before C, and the proof
works at **every** n beyond a C-dependent cutoff, not just
an unknown infinite set. This proves the announced
conditional theorem. Equivalently, without assuming HJLM at all,
a proof of Ψ_k in S₂¹ implies the dichotomy: either a PV-provably
sound NP certification at k in the sense of Def4.27 exists,
or the log-oracle uniform a.e. EF-hard family Γ_n exists.
Only taken under their no-certification premise does the second
alternative follow. The weaker HJLM-style no-certification
premise for bare PV would suffice.

## 4. Consequences and precise unresolved boundary

Under HJLM Assumption2, a sufficient additional hypothesis
for nonproof of Ψ_k and Ψ_EF in ordinary S₂¹ is that no
FP-with-logarithmically-many-NP-decision-queries uniform
polynomial-size tautology family is a.e. superpolynomially
EF-hard. The absence of such hard families in the larger O(log n)
advice class is another, stronger sufficient hypothesis.
This is an ordinary proof-complexity restriction on
families, not a model-existence assumption, but it is **not
established or known to be consensus**. EF p-boundedness
would suffice, but that is already disbelieved and in
some settings gives a trivial semantic approach. The
present theorem offers a necessary consequence of a proof
without claiming the additional premise.

R3429's previous constant-depth source gave a uniformly
FP-generated all-length tautology sequence after choosing
an exterior maximal cofinal stage, and thus an obstruction
under EF optimality. At polynomial round counts, the
stage j(n) need not be FP-computable or stabilize on
infinitely many n. No uniform proof system is obtained
just by declaring the selected Γ_n tautological: verifying
that an arbitrary advice value j is the true maximal
cut is a coNP obstruction (one longer-prefix existence
query suffices to refute it). EF optimality compares
**sound polynomial-time proof systems**, not arbitrary
nonuniformly selected families of tautologies. It does
not establish polynomial proofs of this log-advice
family. Therefore we cannot inherit R3429's EF-optimality
corollary for S₂¹. This is the exact missing uniformity
step, not a new conjecture that merely restates Ψ.

An exact but nonconsensus way to erase the logarithmic advice
is E=NE: encode (n,j) in binary with j≤q(n), so checking
Reach existence uses nondeterministic time poly(n), hence
is an NE language in the compact bitlength O(log n). E=NE
gives a single deterministic E decider on these compact
inputs, costing poly(n). Thus j(n) and Γ_n are then genuinely
FP-uniform; if EF were optimal, the sound proof system with
extended certificates consisting of unary n for these uniformly
computed tautologies would give polynomial EF proofs, contrary
to the above hardness. This yields the conditional nonproof
of both Ψ_k and Ψ_EF in S₂¹ from HJLM2 + E=NE + EF optimality.
Neither E=NE nor EF optimality is generally believed, so this
is only a transparent comparison with R3429, not a preferred
credible-premise claim. EXP=NEXP would yield only quasipoly(n)
time on these compact inputs, insufficient for this exact FP
uniformity argument without further padding that would change
the hardness scale.

For perspective, CLOW *A Theory for Probabilistic
Polynomial-Time Reasoning*, corrected Dec2026 v2,
https://arxiv.org/html/2602.09302v2 Thm1.7 already proves
the original Oliveira 4.3 parity worst-case lower bound
in PV₁. Its explicit correction to the random restriction
lemma is documented by the authors. We do not claim
that direction as novel. Standard P≠NP alone does not
supply HJLM Assumption2 or the no-hard-family premise:
the above has no conventional P vs NP consequence.

## 5. Verified small exact checker and native controls

Prefix3493.lean uses *actual* historical RawParser.verify
and Signed3477.histER, reversed transcript slots,
bounded physical packet length, option-validated signed
reply. The compatibility lemma is literal one-step
append, downward-closed existence, and no-next-prefix
excludes actual bounded historical Val or native ER
packet for its next F. The binary-search bracket lemma
is exact finite arithmetic, not an NP oracle theorem.
This is a native ER analog of the external actual EF
argument; no claim the original HJLM EF verifier is
interchangeable with ER.

controls.py constructs a finite genuine native response
roster with one real Val and one genuine marked EF
refutation (actual conversion/independent check from
R2537/D2538). Candidate input varies with exact previous
slots; at an intentionally blocked stage neither roster
packet is accepted. Binary search finds that maximal
roster prefix. For each finite fixture, exhaustively
compile the literal finite roster checker to a genuine
historical raw CNF, check every valuation with actual
Raw Val, then build actual Resolution refutation of
the impossible next-prefix CNF and convert to marked
native EF, checking both and rejecting truncation.
The full-sized proof check/selection in §3 is external
ordinary Cook compilation; these finite fixtures
intentionally have a missing genuine witness outside
the two-packet roster! Thus roster exhaustion is not
an actual all-response hard formula or EF lower bound.

**Final checked receipts.** Pinned Lean4.26.0 and historical
PaperII; 9 new named principal prints (two axiom-free), no
sorryAx, each accepted. Controls3493 actual historical raw961,
ER711 bits accepted, truncation rejected and positive empty
CNF accepted. Python actual finite roster: eight maximal
positions, 40 existence calls including endpoints, 24 binary
search calls, 510 actual raw truth rows, 502 native Resolution
records, 42136 ER bits, 6264723 EF bits. The real SAT witness
outside the roster is explicitly verified to prevent
overinterpretation. Reproduce from repo root:

    python research/atg/continuation/C3489_C3496/R3493/controls.py
    bash research/atg/continuation/C3489_C3496/R3493/replay.sh Prefix3493 Controls3493

Historical NativeERSound2537 and Signed3477 builds are
dependencies, their reports excluded from new count. No push.
