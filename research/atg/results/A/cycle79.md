# A79 · A common seeded catalogue for proof size and random selection

Cycle 79, A. Proposed proofs for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [PI-99](../../proofs/catalogue75.md), [L78](../L/cycle78.md), [X78](../X/cycle78.md), [L75](../L/cycle75.md), [L68](../L/cycle68.md), [PI-81](../../proofs/ascent57.md). T denotes bare universal PV₁, U the true universal FP theory, J all true unary NP totalities with fixed polynomial witness bounds. Keep ordinary v1, marked lengths m, arbitrary verified outputs and inclusive (n+2)² updates. Use default 2 for invalid codes. Assume no separation.

## A79a · Audit of corrections, uniform proofs and random advice

I pass L78c,d. In the forward direction, the legal tables may exist separately at different powers. A projection carries its passing bits, also when the wider table has different padding. Every retained challenge against a cell is among the ambient challenges, so the cut satisfies each used premise. For the converse, in a model with a perfect e the bounded test for an acceptable cell can be evaluated and a cell found by the [PI-89](../../proofs/induction65.md) compiler using e. For each represented index the corresponding output passes. A polynomial loop collects the whole table by applying that one term at all indices. This is where the fixed-clock solver matters. The counter method discards only illegal answers, even for adaptive correction indices, with additive cost across cells.

I pass X78b with the in-box guard. In its forward proof fixing the word-computation bits costs a closed evaluation, while the assignment remains arbitrary. In reverse, uniqueness of the word computation matches the generated theorem and the J witness. Testing an arbitrary trace existentially would destroy this argument. Use the fresh and distinct extension convention of X78a throughout.

Let K be all true L78c unary tests with an inverse-polynomial fraction of legal answers at every size. Then T+K proves L₂ iff there is a randomized polynomial-time refuter with success at least 2/3 on every valid e. With J added, require the same guarantee only on e succeeding on a common standardly positive FP word F_m. Negation in each case is a mismatch between the indicated proof and algorithm criteria.

Indeed, for the fixed proof of L78c take N cells and a common polynomial bound B≥1 on all reciprocal densities, at a given input length. Independently presample B(3N+3) trials for each cell. With probability at least 1−N exp(−3N−3)>2/3 every cell has a legal trial. Initialize to first trials and advance only the corrected cell. No legal cell advances. The deterministic number of calls, all presampling, the rectangular tapes and verification fit polynomial budgets even on failure. Under J use the assignment from actual success on the compiled F_m to decode the J rectangle before starting. In reverse take m+3 independent seeds of the randomized procedure. Failure on any relevant program at the length has probability at most 2^m 3^(−m−3)<1/2 by the union bound. The universal test on one common trial list checks first verified success on each relevant e. It is a K axiom. With J supply the one positive pair on F_m for the remaining programs. No internal counting principle is assumed.

## A79b · Three tests on the same propositional family

Modify [L72b](../L/cycle72.md) by giving a candidate i one further input h of some fixed polynomial width b_i(m) included in its syntax. Use the same bounded-number tape formulas, outer markers, projections and two deterministic output graphs for the failure pair and its actual trace. Take the quantifier-free propositional translation of T_i → H_i and substitute **only** h by constants. Denote this formula by C(i,m,h). Keep E free of marked length m and both tapes free. All syntax and circuit width calculations are polynomial for fixed i. Include a harmless conjunct with m distinct fresh variables each joined to its own negation by OR, so formula length is at least m. This conjunct has uniform short PK proofs and may be dropped throughout if the encoding already guarantees that length.

For q≥1 put m(q)=q+2+36q(ceil(log₂(q+2))+12), including the outer program marker. Each row below requires **some fixed i and c≥1** such that at every q there exists a seed h meeting its test at m=m(q). No effective choice of h is required.

| Arithmetic or algorithmic condition | Test for C(i,m,h) |
|---|---|
| T+J proves L₂ | An ePK proof of length ≤(m+2)^c |
| U+J proves L₂ | A proof of length ≤(m+2)^c in some one fixed Cook–Reckhow proof system |
| PB, the single polynomial horizon | Tautology |

Each row is an equivalence. A counterexample would give either side of some row without the other. In every row it suffices that for every sufficiently large integer Q there is **one** q in [Q,Q^d] passing the same test for fixed d≥1. In this weaker condition one can allow any fixed finite list of candidates and systems, choosing among them anew at each Q.

### Forward implications

For T+J take the bare conditional and standardly positive F_m of PI-99. Use h as a padded marked pair for F_m. On arbitrary E and h the new candidate first checks the syntax of h and its word equality with F_m. If e is invalid return 2. Otherwise, on a passing h, return h if e misses its word and return R(e) if it succeeds. Make the actual trace as part of the deterministic computation. T proves success conditional on the good-pair and equality checks, by the original derivation. The choice of h precedes E.

Using the graph bridge of L75c and X78b gives a bounded-number theorem of V¹ with that guard and the candidate implication. The guard may include a free computation rectangle for generating F_m. Translate as in [Cook–Nguyen, Theorems 7.51 and 7.48](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=183). At this m choose *any* legal h externally, and substitute h and the correct rectangle into the proof, renaming extensions disjointly. Evaluate the closed guard in PK and cut. This gives the desired polynomial bound with no claim to compute h. The fallback has become an input to the candidate. All provable graph agreements include that input.

For U+J take the semantic implication of L68a. Use the same deterministic candidate. Make a sound polynomial-time proof checker by adjoining to an ordinary complete truth-table system a second proof format. Its certificate gives unary q and the pair h. Check its positive verification, equality with F_m and exact syntax of C(i,m,h). Accept exactly on passage. The fixed semantic implication ensures soundness of this format on all standard strings. This gives a Cook–Reckhow system by sending malformed certificates to a fixed tautology, with a polynomial generation bound in the length of the certificate itself. Internal T verification of this soundness is unnecessary. For PB, [PI-81](../../proofs/ascent57.md) gives an FP/poly refuter. Use its advice as h and append actual run computation, producing the tautology.

### Reverse implications and the interval quantifier

Appending unreachable states takes any Q-state code to a q-state code for q≥Q. In old rows replace destinations Q,Q+1 by q,q+1, update destination widths, and pad by legal rejecting rows. At each step old active states, scans and outputs agree, with halt codes relabeled. The invariant is checked on complete polynomial arrays by the [L65a](../L/cycle65.md) argument. Thus the same challenge transfers down without changing its length, even at the deadline. For any finitely many initial exceptions below the first threshold, pad to a fixed standard successful size. The enlarged bound is still polynomial.

In the proof rows one true J premise supplies, on unary Q, the unary q, selected finite index, h and proof within the polynomial bounds, checking the exact target. For ePK, V¹ proves soundness for this convention by the line evaluation, extension computation and translation adequacy argument of X78a. Equivalently a hypothetical model of T+J with a perfect e has full bounded induction by PI-89 and can perform those evaluations in the first-order coding. For an arbitrary fixed Cook–Reckhow checker its soundness on any supplied valuation is itself a true universal FP assertion and belongs to U. In either case use the padded program and its actual tapes. The implication forces a genuine miss for that program, contradicting perfection. The J premise also covers nonstandard Q, using Q as a length obtained from the program header. No uniform choice over individual program bits is made. In the tautology row actual tapes on padded programs give ordinary standard failures of polynomially bounded size for all Q because m(q) and every candidate width are polynomial in Q. This proves PB.

### A79c · Consequences for arbitrary proof systems and density

If T+J does not prove L₂, for every finite list of seeded candidates and every c,d there are arbitrarily large Q such that **no seed at any q in [Q,Q^d] for any listed candidate admits an ePK proof within (m(q)+2)^c**. The same argument works simultaneously for finitely many systems whose soundness on the indicated translations is provable in a fixed bounded level, by PI-89. Under U+J nonproof it works simultaneously for any finite list of standard Cook–Reckhow systems. This is the contrapositive of the interval test. It concerns a gap in proof *size* only when tautologies are present.

If PB holds there is one candidate with some tautological seed at every q. Thus PB and T+J nonproof exclude polynomial boundedness of ePK. PB and U+J nonproof imply NP ≠ coNP by [Cook–Reckhow, Propositions 1.1 and 1.4](https://www.cs.utoronto.ca/~sacook/homepage/cook_reckhow.pdf#page=4). More directly, if NP=coNP then every unary ∃h∀z polynomial test has an NP witness consisting of h and a certificate for passing all z. Soundness of this certificate on each z is a true universal FP axiom. Thus U+J proves every true unary test of L78c. Applied to the PI-81 advice test this gives the same implication. For T+J the soundness step needs a derivation. NP=coNP alone does not provide one here.

If a randomized refuter exists, choose any fixed a≥1. By taking m+(m+2)^a+2 independent trials as h in a first-success candidate, **at least 1−2^(-(m+2)^a)** of its seeds give tautologies at each q. Under the corresponding nonproof all these tautologies simultaneously lack short proofs on the indicated intervals. Formula lengths are polynomial in m and bounded below by m, so exponents can be increased to express the proof gap relative to formula length. This gives a uniformly samplable distribution with an exponentially small possible fraction of nontautologies. It does not claim all sampled formulas are tautologies.

None of T+J nonproof, U+J nonproof or NoRef₂ is derived from P ≠ NP. NoRef₂ by itself does not exclude a common fallback under J. No separation or priority is asserted.

## Earlier work, tests and review

The earlier doc/plan/tensor_pv1/84_CONSERVATION.md and doc/paper/pv1/successful-sat-traces.tex conserve open ∀∃ goals under other successful-trace premises. They do not grant arbitrary unary NP certificates. The length filter in doc/plan/tensor_pv1/298_LENGTH_FILTER.md and the syntax of doc/paper/pv1/shortest-ef-refutations.tex concern uniqueness or optimality of proofs. Here no uniqueness or minimality is required. L75c used one fixed shared pair disjoined with an unseeded candidate. The added width and unreachable-state padding permit a joint comparison of systems and lengths. The a priori density in A79a is external, unlike a premise proving a counting bound internally.

From atg run python3 -B verify.py --lean. The following exhaustive check of random cell repair considers three cells with arbitrary nonempty legal sets of two-bit answers. Each gets eight independent trials. Python 3 prints A79 3375.

```python
from itertools import product
from fractions import Fraction as F
done=0
for masks in product(range(1,16), repeat=3):
    allgood=F(1)
    for z in masks:allgood*=1-(1-F(z.bit_count(),4))**8
    assert allgood>F(2,3)
    done+=1
print("A79",done)
```

Check the assignment width before substitution, all proof-system soundness premises, the status of initial exceptions and the Q to q header change. A next test is to derive a genuine computational consequence from the existence of many seeded tautologies when the accepting proof system is fixed independently of the candidate.
