# R3429 — fixed-polynomial EF lower bounds, and the hard no-prefix alternative

This addresses Oliveira 5.14, not ordinary signed SAT D. It sharpens
the previously known early-terminal obstacle in R1781 and R1787.
No BRCP, PaidEscape or ordinary unary-hull D. No claim of an
unconditional open-problem solution or consensus on additional premises.

## 1. Actual target and finite witness extraction

Oliveira [survey arXiv:2504.04416, §5.2.2, pp.20–21](https://arxiv.org/pdf/2504.04416)
uses Ψ_EF=∀x∃ϕ≥x [Taut(ϕ) ∧ ¬∃ short eF proof of ϕ], with
quasipoly proof cap |ϕ|#|ϕ|, and asks in 5.14 about the fixed-polynomial
cap. Let Ψ_k be this same precise standard formula with fixed exterior
integer k≥1 and the cap |ϕ|^k, valid formula grammar. This is also the
direct fixed-degree analogue of Krajíček
[*On the Computational Complexity of Finding Hard Tautologies*,
arXiv:1212.1789](https://arxiv.org/pdf/1212.1789), §1, equation LB_P(c)
for P=EF. The standard unconditional KP89 nonproof is for superpoly
cap, not claimed here for fixed k.

Define B_k(x,ϕ,a) (teacher response) as the actual FP predicate:
a has a permitted format and either gives an authentic falsifying
assignment of ϕ, gives an actual syntactically checked EF proof of ϕ
of length <=|ϕ|^k, or witnesses a failed formula-grammar or order
ϕ>=x guard. Witness widths fixed polynomial in |x|+|ϕ|+2;
malformed responses and oversized EF proofs rejected. Then Ψ_k
has literal ∀x∃ϕ∀a ¬B_k shape. Standard universal PV Herbrand/KPT
extraction from an actual proof gives fixed r and causal ordinary
FP terms t_i(x,a_1,...,a_(i-1)), and a provable disjunction
asserting at least one selected B_k fails on every full response tuple.
No efficient TAUT or EF lower-bound decision is assumed.

For convenience restrict inputs to x(n)=all-ones n-bit integer
(the FP unary carrier construction); ϕ>=x(n) implies |ϕ|>=n.
Every valid prefix of responses has total physical length bounded
by one exterior fixed polynomial p(n): induct over the fixed r
terms and the explicit polynomial teacher caps. Include canonical
framing, ordinary width and failed-grammar handling in each
check. No unbounded physical solver traces. Let Reach_j(n,a)
verify a packed length-j tuple of genuine consecutive responses,
with each candidate reconstructed using the actual preceding
response tuple. All fields use explicit polynomial caps. Let
Reach_j(n)=∃a Reach_j(n,a), Reach_0(n) true.

No valid full prefix r exists for *any* n, by the actual KPT
disjunction. Choose the largest j<r for which Reach_j(n) holds
infinitely often. There exists an exterior finite N0 such that
for n≥N0, Reach_(j+1)(n) is false, while Reach_j holds on an infinite
set S of thresholds n≥N0. On every valid j-prefix at n≥N0,
ϕ=t_(j+1)(x(n),a) is genuinely valid, ≥x(n), tautological,
and has no EF proof ≤|ϕ|^k, since otherwise there exists a valid
(j+1)st teacher response. No assumption the final syntactic round
is reachable; the cutoff is selected semantically and need not
be provable in PV or any fixed T.

**External NP certificate extraction (prior R1781 §5).** The language
of all such final ϕ output from valid j-prefixes at n≥N0 is an infinite
NP subset of true EF-hard tautologies. An NP witness consists of n
and the bounded checked prefix; |ϕ|≥n ensures all its fields fit
one fixed polynomial of |ϕ|. Infinity follows from S unbounded.
This does not imply the existence of a certifier with soundness
provable in the published HJLM theory. Adding the actual true-open
eventual no-prefix assertion as axiom gives provable soundness in
the larger theory, but changes that theory. Prior R1781 explicitly
isolated this escape; it is not rediscovered as new.

## 2. New hard-cut dichotomy using genuine EF certificates of prefix impossibility

Hsieh–Jain–Li–Mathialagan,
[*SNARGs for NP from Unprovability of Mathematical Theorems*,
ECCC TR26-098](https://eccc.weizmann.ac.il/report/2026/098/download/),
§4.5 Definition4.27, Assumptions2–3, propose that for some fixed
k no NP verifier V(ϕ,τ) with polynomial explicit certificate size has
both (i) infinitely many genuine tautologies ϕ accepting certificates
and hard against EF cap |ϕ|^k, and (ii) a proof in specified T⊇PV
of the universal global soundness implication V→EF-LB_k. Their
instantiation T=APC1[BPP,LWE,SXDH] includes specific assumptions,
not arbitrary all true open axioms. Use their Assumption2 at its
fixed k; assume T extends the ordinary PV proof/EF reflection
interface. Do not conflate it with nonoptimality or an axiom of
standard semantic truth.

From our actual finite source and maximal j, define Γ_n as the
ordinary fully explicit Cook propositional tautology expressing
    ∀ a [not Reach_(j+1)(n,a)].
This is the negation of the fixed bounded FP prefix-checker,
not a proof that a particular SAT instance is negative.
Construct by the standard circuit-to-propositional translation,
with all inputs of the fixed polynomial cap p(n) (including
framing) and gate value variables. For example if C_n(a,z) is the
conjunction expressing every actual Boolean gate equation of the
FP checker and output accepting, take Γ_n=¬C_n. The fixed
FP checker implements actual raw parsing, proof verification,
term evaluation, and exact padding. Append n explicit tautological conjuncts to ensure |Γ_n|≥n. Size of Γ_n and its construction
time are polynomial in n. PV proves the usual Cook representation:
for every accepted genuine response tuple, compute all gate
values by FP and obtain a falsifying assignment of Γ_n.
No soundness for an arbitrary circuit compiler is assumed: use the
classical fixed-function Cook translation and verified EF soundness
as in Oliveira Lemma5.9 and Cook's propositional translation.
No full object PV proof of all historical wire checkers new here.

By j maximum, Γ_n is genuinely tautological for every n≥N0.
For n<N0 replace Γ_n with a fixed trivial tautology in the uniform
generator; this finite correction is not used in certification below.

**Theorem (external dichotomy).** If PV proves Ψ_k and HJLM
Assumption2 holds at k in T⊇PV, then there exists a polynomial-time
uniform family Γ_n of actual tautologies and an infinite set S
such that, for every exterior integer C≥1, for all sufficiently
large n in S there is no EF proof of Γ_n of length ≤(|Γ_n|+2)^C.
In particular EF is not p-bounded and is not optimal.
This is an implication between the two hypothetical assumptions,
not a proof either holds or that EF is nonoptimal unconditionally.

**Proof.** Fix any C. Suppose there are arbitrarily large n in
S with an actual EF proof π of Γ_n at cap (|Γ_n|+2)^C. Define a new
NP verifier V_C on ϕ with certificate containing:
  - n≥N0 as unary explicit carrier;
  - literal genuine j-prefix a with every response checked,
    candidate ϕ=t_(j+1)(x(n),a) and grammar/order guards;
  - actual EF proof π concluding the fixed Γ_n of length
    ≤(|Γ_n|+2)^C.
Verifier reconstructs Γ_n by its fixed polynomial-time function,
checks equality of actual source output and requested ϕ, then
verifies literal π. All fields polynomial in n and hence |ϕ|;
pad to the exact polynomial certificate width in Definition4.27.
The existence of infinitely many accepting genuine tautologies
follows from S and |ϕ|≥n; exact π is part of each certificate.
No guarantee any π can be found efficiently.

Crucially, **soundness is now provable in ordinary PV**, unlike
R1781's bare transcript check. Given any accepted certificate,
actual EF reflection says Γ_n is tautological. The PV-provable
Cook interpretation says no genuine (j+1)-prefix exists.
If ϕ had an actual short EF proof (or a falsifying assignment),
append its bounded, tagged genuine teacher response to the checked
j-prefix, and compute the accepting gate assignment falsifying
Γ_n. Contradiction. All these constructions are fixed polynomial
functions in the certificate data, and the fixed stage number
allows the required checks term-by-term, no unbounded object
induction. Thus PV proves V_C→EF-LB_k (indeed taut too), as does T.
This proof does not use the truth of the semantic cutoff N0; N0
is simply an explicit checked constant and all accepted π have
genuine reflection. HJLM Assumption2 excludes V_C, contrary to
the alleged infinitely many n.

Apply independently to each fixed C. The same Γ_n and same
S chosen before C witness all the resulting lower bounds; the
cutoff N_C may depend on C. This is a superpolynomial lower bound
along one infinite set, not merely different unrelated formulas
for each degree. To derive EF nonoptimality, add to EF the sound
propositional proof system using a unary n as proof of Γ_n
(and ordinary EF proofs for all other tautologies); the generator
is FP and all its outputs tautological. If EF simulated this
system with polynomial bound in proof size n, an issue would remain
if Γ_n tiny. Avoid it by explicit tautological padding ensuring
|Γ_n|≥n in the definition, e.g. append n tautological conjuncts.
Its reflection still implies the unpadded no-prefix formula taut; construction
remains polynomial. Equivalently simply prove that a purported
polynomial simulation in n would give a proof at most
poly(|Γ_n|). This contradicts the same hard-cut theorem. Hence
EF optimality implies such proof Ψ_k cannot exist if HJLM
Assumption2 holds. Standard non-p-boundedness alone is much weaker
than EF nonoptimality, and EF optimality is widely *not* believed.

**What is new relative to R1781/Z1790?** R1781 showed only that actual
last-round reachability on infinitely many inputs would refute HJLM,
and noted semantic early-stop cutoff is not provable. Z1790 tried
to use no-prefix tautology proof to manufacture a short proof of
the previous candidate but hit the cap mismatch: the no-prefix
formula itself already includes a full proof field and could
be larger than that cap. We do not try to force the extracted proof
of the candidate to fit the cap. Instead a proof of Γ_n of *any
fixed polynomial size* is part of a new certifier for the original
hard candidate, with soundness via genuine syntactic reflection.
The separate polynomial witness budget of Definition4.27 allows
this proof regardless of the learner's earlier response cap.
This yields the exact all-polynomial hard-cut conclusion if HJLM
and provability both hold, and the sufficient (nonconsensus)
conditional nonproof HJLM+EF optimality. No proof excludes the
hard-cut alternative; standard nonoptimality conjecture predicts
hard explicit families and is compatible with this conditional
consequence. Thus neither HJLM alone nor standard known hardness
proves 5.14 here.

## 3. Prior and scope audit

The primary source HJLM Proposition6.2 uses EF nonoptimality to infer a
uniform generator of tautologies hard at infinitely many n
(via reflection for a non-simulated proof system). Its subsequent
suggested equality-to-generator certification accepts even
outputs on non-hard lengths, so that literal proof sketch alone
does not establish *standard soundness on every accepted output*
as required by their Eq4.1. The prior R1781 already noted this
precise point; we do not claim to refute their conjecture or
use that unsafe certificate. The present certificate is sound
via an actual EF proof of a separate prefix tautology, not
equality to an io-hard generator. Standard nonoptimality yields
explicit io hard tautologies, not automatically an infinite
NP language all of whose outputs are hard. Their no-provable-certification condition is distinct from
mere NP immunity of the hard-taut set. Denying all standard-sound
NP certifiers implies denying all T-provably sound certifiers if
T is sound; NP immunity is the stronger assumption, and is not
a known credible independent hardness consequence. We use only
Definition4.27's exact T-provable condition. No claim of a
strict separation of proof-complexity conjectures.

An immediate alternative is HJLM plus the assumption every
uniform polynomial-time tautology family has polynomial-size
EF proofs; for uniformly generated tautologies this is implied by
EF optimality and by EF p-boundedness, neither a consensus premise.
Conversely an explicitly generated superpoly-hard tautology
sequence gives EF nonoptimality as above. Krajíček's variable-input
Cert/Find problem and LO's lower-bound unprovability results are
distinct; no transfer to this unary Ψ_k without the stated proof
source. R1787 already extracted a total FP^NP unary search algorithm,
and its absence sufficient for 5.14, with exact prior hardness
obstacles; we do not claim a new version of that result.

## Verification

CutCertificate3429.lean five principal pure logical checks,
two axiom-free, others standard propext, Classical.choice,
Quot.sound. No sorryAx. These check maximal infinitely reachable
finite depth, external eventual cutoff, the certifier reflection
interface, preservation of unbounded output lengths and eventual
lack of bounded certifying proofs. They do not formalize the whole
KPT extraction, Cook translation or object-PV reflection.

controls.py checks a small *explicit finite restricted response
menu*, with genuine raw Val and actual chosen EF style byte
checker/ER-to-EF conversion from D2538. It builds the complete
literal CNF of the menu-accepted prefix choices and actual EF
proofs of its empty extensions via binary resolution tree
conversion, rejecting truncated or wrong-target proofs. This
illustrates the proof-bearing no-prefix interface, not a compiler
for an arbitrary KPT proof, not the actual full universal
response domain, not evidence of hard tautologies. In particular
the finite menus deliberately allow malformed/truncated
receipts; restriction is explicit, and no assumption of no
EF proofs beyond a menu is inferred.

Native checks: 36 restricted-menu raw cases, 168 actual Val checks,
49,344 raw bits, 20 genuine explicit EF no-prefix proofs with
267,076 proof bits, 40 tamper/original-target rejection checks.
Max reachable depths 1,1,2 repeated across 12 thresholds.
