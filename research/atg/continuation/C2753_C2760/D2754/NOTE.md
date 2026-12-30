# D2754 — exact 5.3 polarity, native two-layer SAT source obstruction

No BRCP, variants, or proof-coverage assumptions. D2746 gave
conditional independence of a specific **parameterized**
actual native dWPHP relation, not P vs NP. Here we identify
the rigorous logical implication for original Oliveira 5.3,
then a more fine-grained computational implication on
two literal families of SAT queries, and a direct distributional
lower bound within the actual native source.

## 1. Exactly which P/NP implication follows

Let (arphi_g) be Oliveira's equation (4):
[
 \forall 1^n,F,x\,((\mathrm{Formula}(F,1^n)\wedge
 \mathrm{Sat}(F,x))\rightarrow\mathrm{Sat}(F,g(F))).
]
The FP function symbol g is externally fixed; this says its
particular polynomial algorithm always finds a satisfying
assignment whenever one exists. Original Open Problem 5.3
asks that **no** such fixed g has its correctness sentence
provable in PV1, not that PV1 cannot prove P≠NP.

The proof of Oliveira Theorem 5.16 explicitly uses the known
implication: if PV1 proves a (arphi_g), then each
(T_2^i) collapses to PV1; dWPHP for LPV functions is
provable in (T_2^2). Thus a PV1 proof that any g is
correct would imply PV1 proves **every** such dWPHP
instance. In particular it would prove D2746's actual
parameterized dWPHP sentence (D_{\rm native}) (one fixed
FP function of circuit parameters and bounded seed).
The formula is a standard length-paid dWPHP instance;
its cap (2^a<2^m) is for seed bits, not the unguarded
packed NAND code width. Theorem 5.16 uses a **different**,
unparameterized truth-table-map instance to derive a
lower-bound result; we use only the prior theory-collapse
implication common to all FP dWPHP instances.

D2746 imported the published Ren–Wang–Zhong ITCS2026
nonproof into our specific native parameterized instance
under their ordinary (omega(n))-stretch demi-bit
hypothesis secure against AM/O(1). Therefore under that
premise PV1 proves **no (arphi_g)**. This implication
is known via collapse, not a novel unconditional solution
of 5.3; the cryptographic hypothesis itself implies P≠NP
in standard arithmetic, so the conditional 5.3 nonproof
is already true by soundness under it. The actual native
transfer supplies a precise proof-theoretic reduction,
not a way to avoid the standard consequence of the premise.

**Joint consistency / polarity without assuming a relative
collapse theorem.** The no-single-proof statement suffices
for consistency of PV1 with all the negative fixed-standard
solver sentences jointly. Suppose finitely many
(
eg\varphi_{g_i}), (i=1,\ldots,r), are inconsistent
with PV1. Then PV1 proves the disjunction
(igvee_i\varphi_{g_i}). Define the ordinary finite
portfolio (g^*(F)) by trying these r FP functions and
verifying each actual candidate using Sat/Val, returning
the first satisfying one (fixed fallback if none).
The r is fixed. Using just defining equations and finitely
many Boolean case distinctions, PV1 proves
(arphi_{g_i}\rightarrow\varphi_{g^*}) for every i.
No quantified search or new induction is needed. Hence
the disjunction proves (arphi_{g^*}), contradiction.
By first-order compactness, PV1+all ({
eg\varphi_g})
has a model, expressing the negative standard-solver
side in the exact formulation of 5.3. The same finite
portfolio argument works for true-universal extensions
when individual no-proofs follow by standard falsity.
It does not prove that a formally arbitrary internally
quantified machine/exponent statement is equivalent to
the exterior schema in every model.

In particular there is **no** positive-model theorem here.
We have not shown PV1 cannot prove P≠NP, which requires
constructing the opposite consistency direction. D2746
nonproof of dWPHP cannot simply be read as nonproof of
P≠NP. The known theorem-proof collapse direction is all
we invoked; we do not claim a new relative-collapse object
derivation in PV1 + an otherwise unproved (arphi_g),
nor that a particular chosen model of (
eg D_{\rm native})
itself satisfies every negative solver instance. Joint
consistency above avoids that additional requirement.
Under the cryptographic premise T_PV (all true universal
axioms) in any case contains the individual finite standard
failures of every FP solver; this is not a positive model.

## 2. Exact two-layer source implication for actual range avoidance

For a legal arbitrary multi-output NAND circuit C, D2746
constructed a literal native function F(C,s)=C(s) by the
historical prefix evaluator, and an actual raw Tseitin CNF
(P_{C,y}) with
[
   P_{C,y}\text{ satisfiable }\iff\exists s<2^a\;F(C,s)=y .
]
Its input variables are the seed, its other variables
the uniquely determined data-gate states, and its final
units enforce y's output bits. This is a genuinely paid
poly-size native formula, not a nondeterministic search
oracle; the old marked raw formula grammar and old Val
test are used.

Given **any** fixed polynomial-time proposed SAT solver
g (possibly incorrect), define one FP tester
[
 H_{C,g}(y)=\neg\mathrm{Val}(P_{C,y},g(P_{C,y})).
]
Candidate verification is essential: it cannot declare
a false SAT result for an actually omitted y, regardless
of g. The tester is a fixed ordinary deterministic
polynomial-time computation on y with C as literal
parameter. Use standard time-to-circuit expansion of this
fixed computation (with g's fixed polynomial clock), then
Tseitin gates and a true output unit to construct a second
literal raw CNF (O_{C,g}(y,z)), with y variables at the
initial paid positions and all gate/runtime variables
explicitly paid. Its satisfying assignments project to
exactly the y with (H_{C,g}(y)=1), and for each such y
it has a deterministic satisfying computation extension.
The entire outer CNF is constructible in ordinary FP in
the explicit C descriptor, with a polynomial bound
depending on g but not y. Formula raw-literal unary-name
overhead is polynomial. No enumeration of all y is needed
in this exterior compilation.

The actual fixed algorithm for Avoid runs g on
(O_{C,g}), verifies its candidate, and if valid reads
its first m output bits y. The same g is used on both
layers, not two unrelated oracles. Counting (m>a)
ensures some omitted y; that y necessarily has H true,
so the outer formula is satisfiable. Therefore exactly the
following substantive branches occur:

1. g fails to return a satisfying assignment of the
   outer tester. Then this **specific** known-satisfiable
   polynomially paid outer formula is a missed SAT witness.
2. g returns an actual satisfying outer assignment with
   target y, but y is in the native range. Some seed
   realizes y and thus (P_{C,y}) is satisfiable.
   Since H(y)=1, g(P_{C,y}) fails actual Val. This is a
   missed SAT witness on the **specific** inner formula.
3. g returns a valid outer assignment and y is outside the
   range. Then the explicit actual Avoid algorithm succeeds.

In particular it suffices for g to be correct on just
these two source families; no global SAT solver
correctness is needed for this implication. Under the
published demi-bit Avoid hardness, every fixed g must
miss satisfiable queries in this restricted union, for
arbitrarily large circuit inputs. Otherwise this explicit
deterministic FP Avoid algorithm is correct eventually;
finitely many small input lengths/circuits can be
hardwired with correct outside targets (usual explicit
input length, or bounded circuit size for fixed seed
length in the hardness construction), contradicting
the known all-instance algorithm prohibition. This is a
localization of actual source-level failures, not an
unconditional proof of the global solver schema's
nonprovability. It also illustrates why an inner
membership oracle by itself is not enough for a generic
efficient Avoid algorithm: the second SAT query is made
to the **computed** FP inner tester, not an arbitrary
unbounded inversion oracle.

The five clean Std Lean checks in `TwoLayer2754.lean`
verify these implications from the explicit relation
semantics (four axioms-free), including the exact
three-way branch theorem and local-completeness reduction.
The literal standard compiler semantics is proved
externally above, with D2746's actual inner construction.
The full object proof of this compound machine compiler
inside bare PV is not asserted.

## 3. Sharper density statement using ordinary PRGs or super-bits

Now let C_a compute a standard polynomial-size generator
(\Gamma_a:\{0,1\}^a\to\{0,1\}^{m(a)}),
with (m>a), in the exact above native relation. For
every deterministic FP alleged SAT witness solver g,
define (A(y)=1) iff its output on (P_{C_a,y})
passes old Val. On uniform y, acceptance implies
actual image membership, so its probability is at
most (2^{a-m}) just by counting. If (Gamma_a)
is an ordinary secure PRG, the test or its complement
cannot distinguish its outputs from uniform. For
uniform seed s, therefore
[
 \Pr[\mathrm{Val}(P_{C_a,\Gamma_a(s)},g(P_{C_a,\Gamma_a(s)}))]
 \le 2^{a-m}+\mathrm{negl}(a).
]
Every single sampled formula in this probability is
satisfiable and has a known witness lift from seed s.
Hence this gives an explicit **distribution of genuine
native satisfiable SAT inputs** on which every fixed FP
algorithm has small witness-finding success. Generic OWF
implies ordinary uniform PRG, which can be iterated to
polynomial stretch; taking for example (m=2a) makes
success negligible. In that uniform case the distribution
is samplable by a single FP generator, not merely a
nonuniform circuit family.

The precise security notion for nonuniform C_a is
security against nonuniform polynomial-size circuits, so
that the test may hardwire C_a; uniform OWF/PRG suffice
for the uniform family just described. A one-bit ordinary
Rudich super-bit in the one-sided sense also suffices for
the weaker but concrete
(Pr[\text{successful native SAT candidate}]\le1/2+
\mathrm{negl}(a)): use the complement of A as the
adversary certifying randomness (super-hardness definition
in the original Tzameret–Zhang paper, §3.2):
(Pr_U[\neg A]-\Pr_{\Gamma}[\neg A]\le\mathrm{negl}).
No smoothness or injectivity hypothesis is needed. With
only a demi-bit, zero-error security shows that some
satisfiable inner target must be missed (because zero
misses would give a forbidden zero-error distinguisher);
it does **not** supply this quantitative failure fraction.
These are standard cryptographic implications of
generator inversion hardness specialized to the literal
native SAT distribution, not a new general cryptographic
hardness theorem or a proof that a bare PV system fails to
prove the P≠NP side.

`Density2754.lean` verifies the exact finite successful-target
cardinality bound and cross-multiplied seed success
inequality for the given security gap, including one-bit
stretch. Security and negligibility are mathematical
external assumptions, not Lean cryptography.

## 4. Actual fixture and scope

`two_layer.py` produces the inner omission formulas
and the literal outer tester CNF for a small real D2746
parameterized circuit. It uses an exhaustive table only
for this small fixture, then constructs its actual
Boolean CNF, not a general exponential compiler. One
fixed finite raw-word keyed solver is used within
each branch. Historical Q/Val accepts every real witness,
rejects wrong candidates, and verifies all three source
outcomes: omitted y=0; false missing y=4 with actual seed
0 and missed inner witness; missed outer known-witness
tester. 32 original inner historical-Val checks, 24
outer historical-Val checks, 8 actual finite portfolio
checks. The two additional clean Lean portfolio checks
establish finite candidate correctness. All 10 new
principal Lean prints, including 4 axiom-free, have
ordinary axioms only, no sorryAx. No push.

Sources:
- Oliveira, *Meta-Mathematics of Computational Complexity
  Theory*, Open Problem 5.3, Theorems 5.4 and 5.16,
  https://arxiv.org/html/2504.04416v1 .
- Ren, Wang, and Zhong, *Hardness of Range Avoidance and
  Proof Complexity Generators from Demi-Bits*, ITCS 2026,
  Theorems 5–6 and KPT Theorem 22,
  https://doi.org/10.4230/LIPIcs.ITCS.2026.111 .
- Tzameret and Zhang, *Stretching Demi-Bits and
  Nondeterministic-Secure Pseudorandomness*, Definition 3
  super-hardness and Definition 3.11 demi-hardness,
  https://arxiv.org/pdf/2304.14700 .
- Håstad, Impagliazzo, Levin and Luby, *A Pseudorandom
  Generator from any One-way Function*,
  https://doi.org/10.1137/S0097539793244708 .
