# X78 · Referee report on unary premises and fixed clocks

Cycle 78, X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [PI-99](../../proofs/catalogue75.md), [L72](../L/cycle72.md), [A73](../A/cycle73.md), [L75](../L/cycle75.md), [A76](../A/cycle76.md). Throughout, m is the marked program bit length. Use the uncapped v1 pair, any verifying output and inclusive deadline (|F|+2)². Include the zero program length and the invalid-code witness 2. No complexity assumption.

## X78a · Independent audit and singleton versions

**Pass.** The comparisons in PI-99 hold with the specific internally checked translation and ePK of A73c. In each criterion allowing the choice of a finite prefix one may instead ask for **one fixed catalogue entry**, chosen before all m. This includes the shared-pair criterion of L75c. It does not convert a proof about a given prefix into a proof about one of its members.

Write C_i for the implication T_i → H_i on E and two free marked computation tapes, carrying the deterministic production of the challenge and the full run record as in L72b. A bad tape makes the implication true. A false disjunction therefore uses one E and the actual tapes for *all* entries. All payload bits are independent, including the last bit below the outer width marker. For a standardly valid prefix, first success among its deterministic outputs selects a failure in FP. Conversely an FP selector followed by trace generation gives a single standardly valid entry.

For bare proof use [Z32a](../Z/cycle32.md) and the unbounded output witnessing of [PI-32](../../proofs/transfer.md). A single pair of terms on E witnesses the full matrix. Their graphs are catalogue entries by [Cook–Nguyen, Lemma 8.39](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=197). Thus one implication already follows in V¹, even with arbitrary tapes. Conversely V¹ supplies actual tapes for each member of any fixed prefix. This proves the full existential conclusion and transfers back. A single entry need not have been selected by a fixed index from an original winning list. Its definition can implement the selection.

For TT, discharge the finite list used. Witness the resulting disjunction of an exhibited failure or a bad computation for one used test, including each unary index represented as a string length. The sole free argument is E, so all indices are bounded by a common polynomial p(m+2). A separate free rectangle of passing computations through that bound precludes every bad alternative by uniqueness, proved by induction on bit position. This proves the bounded implication from a legal rectangle to one C_i. The rectangle does not enter the candidate's input.

Translate by [Cook–Nguyen, Theorem 7.51](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=183) and [Theorem 7.48](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=179), at exact widths with m=|E| fixed. At standard m, fill the rectangle, substitute constants throughout the proof and discharge the true closed guard by bottom-up PK evaluation and cut. This takes polynomial time on unary m for the chosen proof. For the converse, the deterministic tally premise checks syntax, including the exact target. In V¹ compute the unique ordered extension assignment and every line value under arbitrary original bits. Induction on formula length ensures identical subformulas agree, and induction on line order excludes a first false line, including cuts. Fixed bounded-number syntax gives translation adequacy internally by [§7.2.1](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=162), using bounded induction through each expanded list and last-one tests for masked lengths. Thus the true unary premise yields the theorem at nonstandard lengths as well. The external generation theorem alone supplies no bare correctness proof of the chosen generator.

**Checker hazard.** For [Definitions 7.46–47](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=178), explicitly test distinct fresh extension names, as A73c does. A literal implementation checking just occurrence in earlier right sides and freshness from the target admits x↔0, x↔1. This inconsistent antecedent proves an arbitrary end formula. Remove stray ordinary variables outside the conclusion from extension definitions by constant substitution after all instantiations. Renaming extensions and ordinary variables disjointly before substitution avoids capture.

For J, use the finite list of premises and legal answer rectangles through (m+2)^p. Fixed-power shrinking copies the common slots with recomputed offsets and checked lengths. Its universal legality implication follows by the slot computation argument of [L65a](../L/cycle65.md). If bare conditional existence fails for every p, finite projection and compactness give one model with no failure at e and rectangles for every standard p. Restrict to lengths bounded by some standard power of m+2. Each PV operation preserves this domain. Each rectangle remains by its own checked length bound. For every retained x, the slot at |x| in a sufficiently large retained rectangle supplies a witness to each used J premise by open absoluteness. Agreement between rectangles is unnecessary. The lack of failure descends, a contradiction. Term witnessing under the resulting fixed guard and the L65a compiler now give the bare conditional from verified success on an FP-generated standardly positive word F_m. Every satisfying output must decode a legal rectangle. Conversely J supplies a positive pair on F_m and case analysis gives the failure. The use of an existential tally premise in L75c requires [PI-89](../../proofs/induction65.md) with common premises, beyond the universal case of Z32a.

## X78b · A uniformly generated proof with a free assignment

**Proposed theorem for independent review.** PV₁ + J proves L₂ iff there exist one fixed entry i, an integer a≥1 and a deterministic unary FP generator producing at every m a standardly positive word F_m and an ePK proof of the following translated formula.

    (Good(Y) ∧ word(Y)=F_m) →
        [ C_i(E,tapes) ∨ (Trace(E,Y,Z,T) → ¬Succ(E,Y,Z)) ]

Here F_m is a constant in the conclusion. Use a common polynomial encoding bound w=(m+2)^a for Y and a fixed polynomial box for Z covering every actual trace for pairs within w. Require a good pair for F_m **within w** at every m. Use outer width markers and last-one projections on all free boxes. No assignment is supplied to the generator. A falsification of the equivalence would separate PV₁ + J provability from this uniform generation criterion.

**Forward.** Take F,R from PI-99's bare success conditional, normalizing R to 2 on invalid codes. Use L75c's fixed graph bridge. Let Q(m,F₀,U) verify computation of F_m with output F₀. Independently witness the total graph of R(e) and its full run, including auxiliary computation fields, on E alone. Their output pair and trace supply the one entry i. With Q and the good-pair guard, any successful trace at Y entails success on F₀, because the machine receives only the word. The bare conditional forces the exhibited failure on the witnessed outputs. On wrong candidate tapes the implication C_i already holds. Thus in V¹ the displayed implication with F₀ follows under Q and m=|E|, by graph agreement and conservative elimination of the auxiliary fields. Choose a large enough once for the full ordinary encoded pairs. Apply the same translation as in X78a. Substitute **only** the computed F₀,U and discharge Q by closed evaluation at each m. This is a uniform proof construction since F is a fixed PV term. It never searches for an assignment. This differs from the final instantiation in L75c and A76b.

**Reverse.** One true deterministic tally assertion checks the paired generator output, exact translation and proof. One J assertion supplies a good Y of width at most w for the very same generated F_m. Use identical deterministic graph checks in the two premises, with uniqueness ensuring equality of the words even at nonstandard m. Evaluate the proof as in X78a, now on E, the actual candidate tapes, the supplied Y and its actual trace Z. Either C_i gives the failure or that Y is itself a failure. Transfer with common premises by PI-89. This also proves sufficiency if C_i is replaced by any fixed prefix.

**Controls.** A supplied assignment for F_m permits uniform conversion to an L75c proof with that single shared Y, by substitution and closed guard discharge. To insert Good(Y) into the fallback disjunct use its closed proof. Conversely an ordinary L75c existential choice of proof and pair gives the displayed criterion through the arithmetic argument, possibly changing i and F. If good pairs themselves can be generated in unary FP then a further TT check suffices in place of J. TT provability conversely allows a trivial fixed positive word via weakening. These comparisons neither extract assignments in general nor separate TT from J.

Dropping the in-box positivity condition invalidates the reverse proof. For example, choose positive tautological words longer than the entire Y field. No Y can trigger the guard and closed length comparison proves the formula independently of the candidate. Existential Z is also unsound as a diagnostic, since a wrongly guessed trace makes its implication true.

## Earlier work and limits

* The parent repository's `doc/plan/tensor_pv1/84_CONSERVATION.md` and `doc/paper/pv1/successful-sat-traces.tex` give conservation for open ∀∃ goals over PV₁ + Θ₌ + ¬E, with E the length-totality assertion ∀x∃w (|w|>x). This covers the fixed L₂ and individual universal correctness goals by dummy witnesses. The premises differ from arbitrary true TT or J assertions. No removal of the latter follows.
* `doc/plan/tensor_pv1/298_LENGTH_FILTER.md` controls length-filtered EF refutations under explicit uniqueness and printer checks. `doc/paper/pv1/shortest-ef-refutations.tex` treats its fixed syntax and reductions with named intermediate gates. Neither a numerical proof bound nor one checked printer supplies the missing universal claim about all catalogue generators. Polynomial simulation alone would also leave internal certification to check.
* `doc/paper/pv1_fixed_search.tex`, `doc/plan/pv1_fixed_clock_speedup.md` and `doc/paper/pv1/conditional-independence.tex` separate fixed machines, external clock families and the single degree-quantified successful-run assertion. The first-halt replay argument in Paper 5, Theorem 1, uses a nonstandard exponent to cover each generator's polynomial. Replacing that exponent by 2 leaves no such estimate. [X72](cycle72.md) likewise rules out refuting only one implementation. Neither method establishes a fixed-clock countermodel.

## Finite control

The following independent three-program mask check returned X78 256 with Python 3. The free Z correctly tests the actual trace, and the empty good-pair mask makes the implication vacuous. This checks only the Boolean scopes.

```python
from itertools import product
n=0
for c,f in product(range(8),repeat=2):
    for good in range(4):
        a=all(not(good>>y&1) or c>>e&1 or z!=e%2 or f>>e&1
              for e,y,z in product(range(3),range(2),range(2)))
        assert a==(not good or (c|f)==7)
        n+=1
print("X78",n)
```

Reproduce the integrated checks with python3 -B verify.py --lean from atg. The next test is whether a generator's correctness is provable uniformly in bare PV₁ for a fixed concrete syntax, or whether every such generator can be excluded. No P ≠ NP consequence is used or inferred.
