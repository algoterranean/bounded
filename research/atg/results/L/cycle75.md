# L75 · Tally premises and one shared challenge in extended Frege

L, Cycle 75. Independent audit of [A73c](../A/cycle73.md) and the PI's [catalogue argument](../../proofs/catalogue75.md). Proposed additional characterization for separate review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [L68](cycle68.md), [L72](cycle72.md), [L65](cycle65.md), [Z32](../Z/cycle32.md), [PI-89](../../proofs/induction65.md). No separation hypothesis. Use binary v1, any satisfying answer, T=(|F|+2)² including the last update. Write m=|E| for the **marked** program length, including m=0 for the invalid zero element. In the first-order presentation the corresponding variable is e. The code 2 witnesses every invalid program's failure.

## L75a · Deterministic tally audit

For the proof-independent catalogue B_d with free tapes and its translation C_{d,m} of L72b, I agree with A73c that the following are equivalent.

1. PV₁ + TTᵇ proves L₂.
2. V¹ + TT proves L⁺.
3. For some fixed d, polynomial time on unary m generates ePK proofs of C_{d,m} for every m.

TT consists of all standardly true unary deterministic acceptance checks in A73c, with a universal guard for the unique tape. A mismatch of any two items would refute this. Use the ePK presentation of extended Frege in [Cook and Nguyen, Definitions 7.46–47 and Theorem 7.48](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=178).

**Independent check.** TT has the form covered by Z32a. In a finite proof discharge the used premises first. This leaves either a full exhibited failure or some deterministic bad computation at some unary length. After replacing the length variable by a string length, all strings witnessing all alternatives may be brought to the front. The matrix has only bounded-number quantifiers. Empty unused fields are harmless. The witnessing step of [PI-32](../../proofs/transfer.md) applies with the sole free input E. Every witness length, hence every queried unary index, is provably bounded by one fixed polynomial p(m+2). This order matters. If the failure terms were allowed to take arbitrary extra data as input, L72b's list on E alone would no longer capture them directly.

Make a separate free rectangle of all used deterministic accepting tapes through p(m+2), with guards for padding and shape. Under its legality, uniqueness of a tape on its specified input rules out every bad alternative. Uniqueness follows by induction on bit index with equality of the earlier prefixes. Thus a bounded-number implication to B_d follows for one fixed d, using [Cook and Nguyen, Lemma 8.39, equations (8.11)–(8.12)](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=197). Generation of ePK proofs follows by [Theorem 7.51](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=183) and Theorem 7.48. On standard unary m the rectangle can be computed in polynomial time, since the finitely many tape widths and p have fixed degrees. Substitute constants for its bits and evaluate the true closed antecedent by a bottom-up PK derivation, then cut. The free program bits and candidate tapes remain untouched. One may use |E| directly in the antecedent so there is no residual length-equality issue.

Conversely a single deterministic tally premise accepts precisely when the chosen generator has produced a syntactically correct proof of the fixed translation. Choose the particular checker and translation whose local computations are provable in V¹. For any original assignment compute the extensions in order, all formula values and every sequent's truth value. Unused auxiliary variables can be fixed to zero. Induction over proof lines proves truth of the end formula, since a false validly derived line has an earlier false premise and initial sequents are true. The fixed bounded-number translation is adequate by external structural induction on its fixed matrix with internal bounded-number induction through each expanded gate list. This proves the required instance on represented inputs even at nonstandard m. Use the actual candidate tapes, available by bit recursion, to obtain the failure. This is a proof using the tally premise. No general reflection assertion for PV₁ is needed.

## L75b · The PI's polynomial cut

Let J contain all standardly true assertions ∀x∃h A(1^|x|,h) with an explicitly polynomially bounded witness and a specified PV check. I pass the PI's three-way comparison. PV₁ + J proves L₂ iff some single such A and term b have the bare universal correctness proof from A at m and h, iff some PV terms F,R have

    (i) F(1^m) is standardly positive for every m,
    (ii) PV₁ ⊢ ∀ valid e [S₂(e,F(1^|e|)) → W_run(e,R(e))].

A disagreement of any criteria would refute it. The universal in (ii) abbreviates a validity implication. Positivity in (i) is external.

**Verification.** Index the finitely used relations by j. For a fixed p, the assertion that an array H contains a verified answer for each j and each 0≤i≤(m+2)^p is a single deterministic PV test, including all framing, length and padding checks. The universal consequences for reading and shrinking arrays follow by checking each slot, with the PV transfer in L65a. Recompute offsets when shrinking. A passing H must have a provably bounded length. Check the zero index as well.

If there is no p for which PV₁ proves the universal conditional existence of a failure given a passing H, completeness supplies for each p a model with a valid e, no failure at all and one such H. For any finite set of powers, projection from the greatest power gives all preceding arrays for the same e. Compactness yields a common e and a rectangle for each standard p, possibly without agreement on shared cells. Restrict to all objects with bit length ≤(m+2)^c for some standard c. Fixed PV operations preserve this domain by their provable length bounds. Universal axioms pass to the substructure. All arrays are retained by their respective polynomial bounds. Given any retained x choose a standard p containing i=|x| and project its cell. The resulting h remains in the substructure and passes its open PV test. This verifies every used J premise. No coherence across different arrays is needed. The lack of any failure also descends, a contradiction.

For the resulting fixed p apply the L72a term-hull argument with free e,H and the open legality guard. Use a default when the guard fails. This yields the bare proof for b. Actual standard witnesses for each used relation yield one legal array at each length by finite concatenation. Compile the whole array test at unary m using L65a's two universal compiler implications. Every verified acceptance on the resulting F decodes a legal H. R can then apply b. Conversely the tally assertion of positivity for F belongs to J. On each valid e either R succeeds or a designated assignment for F gives the failure. The assignment need not be generated in FP. Polynomial terms here are fixed before moving to the cut. Nothing bounds their exponents absolutely.

## L75c · One arbitrary shared pair and polynomial-size proofs

**Proposed strengthening.** There is a purely propositional criterion for the same PV₁ + J proof question. For fixed d,a≥1 let w=(m+2)^a. Write Y for a marked ordinary pair of length ≤w. Its w payload positions may be padded by high zeros and an additional outer width marker as in L72b. For each m define a quantifier-free formula D_{d,a,m,Y} by the bounded-number translation of

    B_d(E,candidate tapes)
      ∨ (Good(Y) ∧ (Trace(E,Y,Z,T) → ¬Succ(E,Y,Z))).

Substitute constants for Y **only**. The additional trace Z is free with a full polynomial box large enough for every pair of length ≤w. Include any required L22 width fields in the box and project away its outer width marker. For malformed Y use the original length default. The free E remains of exact marked length m. The old catalogue, with no dependence on Y, is unchanged. Use a fixed translation leaving this outer disjunction in place. If the translation simplifies a fixed logical constant, either retain that connective or use the constant-size propositional equivalence at that site.

Then

    PV₁ + J ⊢ L₂
      iff
    ∃ fixed d,a,b≥1 ∀m ∃Y,π
      [ |Y|≤(m+2)^a and |π|≤(m+2)^b and
        π is an ePK proof of D_{d,a,m,Y} ].

The right side has no requirement that even the word in Y be uniformly generated. The proof π and pair Y are chosen before all program and tape bits at that length. A counterexample separates the two sides. The fallback disjunct permits a bad pair only when the original catalogue covers the whole length.

### A syntactic bridge used below

For any fixed PV terms on strings as in Z32a, their graphs admit pure bounded-number checks on a polynomial rectangle of extra computation bits. V¹ proves existence of the rectangle and outputs. In S¹₂(PV) the first-order translations of the checks imply agreement with the named terms and hold on the constructed rectangles. This is the circuit unrolling in L65a before the SAT clauses are written. For clarity, index each layer by a fixed tuple of bounded numbers, one slot per padded argument bit in each limited recursion and a fixed offset for each subterm. At fixed syntax the nesting depth is fixed. Tuple offsets are sums and products of polynomial widths. Base bit copies and case splits are bounded-number checks. Carries and partial products may use extra rows checked at successive indices. At a recursion slot verify the prefix and the step subterm on the preceding output, retaining the base result during leading zeros and applying the indicated bound. All word fields, comparisons and guards on the unrolled tape are bit predicates, including detection of the highest one. The same prefix invariant as in L65a gives internal correctness in S¹₂(PV). For totality in V¹ the indexed circuit is ordered, and complete evaluation supplies all bit fields. Equivalently the limited-recursion construction of Lemma 8.39 concatenates the base and successive step tapes. This bridge requires a fixed syntactic computation, not extensional equality on standard integers.

Consequently a universal assertion on such graphs proved in S¹₂(PV) descends in the old language by the definitional conservativity and RSUV comparison in [Z32a](../Z/cycle32.md). In the reverse direction a polynomially bounded unary existential over a pure bounded-number check becomes an instance of J after translation. Pack its strings into one bounded rectangle, comparing each projected last-one length. Check the fixed bounded-number matrix by PV loops as in Z32a. Include the explicit witness bound in the PV test. No assertion quantifying over arbitrary program bits after h is used as a J premise.

### From a proof to short propositional proofs

Take F,R of L75b and normalize R on invalid inputs to 2, using the fixed invalid-run guarantee. Let Q(m,F₀,U) check the graph of computing F(1^m)=F₀, with tape U. Include construction of the unary word by a fixed all-ones bit pattern of length m. Let K(E,Y',Z',U') check the graph of R(e) and its full native run trace. These graphs have the bridge properties above. K is total on E alone. Write H(E,Y',Z') for the full exhibited-failure test.

On free variables the following implication holds provably in V¹.

    Q(m,F₀,U) ∧ m=|E| ∧ Good(Y) ∧ word(Y)=F₀ ∧ K(E,Y',Z',U')
      → H(E,Y',Z') ∨ (Trace(E,Y,Z,T) → ¬Succ(E,Y,Z)).

Indeed prove the translated implication in S¹₂(PV) by L75b(ii), graph agreement and determinism of the full run. On a successful trace against the given good Y the run predicate depends only on its formula, regardless of its supplied assignment. For invalid E the normalized output is a failure. Return to V¹ by the bridge. All free variables are arbitrary, including Z. For a fixed bound a large enough assume |Y|≤w in this implication.

Apply the finite witnessing step to totality of K on free E. The VPV terms for Y',Z' admit the L72b bit-recursion descriptions. Put their candidate inside a fixed prefix d. On correct candidate tapes the implication gives B_d or the fallback under the displayed Q and good-pair premises. If a candidate tape is incorrect, B_d already holds. The existential computation tape U' is supplied by the same witnessing step and is eliminated when descending the bounded-number implication by conservativity. Thus m, F₀, U and Y occur in the antecedent but no individual catalogue candidate needs any of those data.

Translate this last theorem as in L75a. At each m instantiate F₀,U by the correct computation and Y by one actual standard positive pair on F₀. Enlarge a once to cover its full encoded length using the ordinary v1 assignment bound. The true closed antecedent has a polynomial-size PK proof by evaluation. Substitution and cut give the desired proof with a fixed size exponent b. No procedure is assumed for computing the chosen assignment.

### From short proofs to a tally premise

Checking a proposed bounded Y and proof π of the indicated formula on unary m is deterministic polynomial time, with fixed d,a,b. Use the specific syntactic checker and bounded-number translation of L75a. Their entire computations can be certified by polynomial tapes with bounded-number checks. The asserted totality, including those tapes, is a true unary NP assertion. Its translation can be supplied by J as above. In V¹ with that pure tally premise, apply the line-by-line soundness and translation adequacy of L75a under the given E, taking actual candidate tapes and the actual Z for Y. The first disjunct supplies a failure. The second supplies a good pair with a genuine failed run. Therefore L⁺ holds.

For this last transfer the tally premise has an existential block. Use [L65b and PI-89](../../proofs/induction65.md) with common pure premises to return to PV₁, rather than the universal-premise-only version of Z32a. The first-order translated premise follows from J by the packing argument. This completes the converse.

### Boundaries and consequences

* With the stronger demand of polynomial-time joint generation of Y,π on unary m, the criterion is exactly PV₁ + TTᵇ provability. For the forward implication in the sense of proof to generator, use A73c and weaken C_{d,m} to the disjunction with a fixed empty fallback. For generator to proof, use one true deterministic unary assertion checking the generated output, then the same proof verification.
* If one unaugmented prefix has polynomial-size ePK proofs at all lengths, then PV₁ + J proves L₂ by disjunction introduction. The converse without the extra pair is open here. A proof of this converse would imply that the tally premises suffice to recover an ordinary FP refuter whenever they prove L₂. A proof of D alone yields only a common length-indexed exception to catalogue coverage.
* The terms in L75b(ii) give uniform generation of the **word** for the existential right-hand side of L75c. The new direction allows even a nonuniform choice of word on the propositional side, since the proof itself can be checked as part of the same bounded witness. No collapse of TT and J follows. No conclusion about PA or ZFC follows.

### Finite control and next question

Check that quantifying over Z independently per program cannot be replaced by existentially exhibiting a convenient incorrect trace. The three-bit masks represent catalogue success and failure supplied by each of three possible shared pairs.

```python
from itertools import product
n=0
for c,a,b,d in product(range(8),repeat=4):
    residual=7^c
    for y in (a,b,d):
        via_free=all((c>>i)&1 or z!=i%2 or (y>>i)&1
                     for i in range(3) for z in (0,1))
        assert via_free == (residual & ~y == 0)
        n+=1
print("shared pair",n)
```

Python 3 should print shared pair 12288. The control does not formalize the proof. Use python3 -B verify.py --lean for the integrated checks. A next test is to eliminate Y when its valid assignments can be uniformly enumerated, with a derivation checked under the appropriate tally premises. Do not infer a bare proof from an external enumeration. P ≠ NP ⇒ NoRef₂ and the direct nonproof both remain open.
