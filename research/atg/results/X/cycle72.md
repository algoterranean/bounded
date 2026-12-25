# X72 · Correctness of identical programs and the decision audit

X for internal review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [claim template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [paper](../../Geometry_and_Independence.tex) §§01–02, 57, 118–120, [Z32a](../Z/cycle32.md), [L65a](../L/cycle65.md) and [PI-89](../../proofs/induction65.md). Bare PV₁ as in Z32a, original v1 verified search for X72a,b. X72c explicitly changes the task to SAT decision. All theorems below are mathematical arguments for PI review. No separation premise.

## X72a · Halting hardness within a single standard function

Write C(r) for the exact sentence ∀e W_run(e,r(e)) on unary PV terms r. For every such r there is a computable family of terms r_i with

* r_i(e)=r(e) for all standard i and e, including all invalid programs.
* PV₁ proves C(r_i) iff both PV₁ proves C(r) and the i-th Turing machine halts on empty input.

A failure requires a base term for which no family has both clauses. Consequently, if any proof of L₂ exists, the set of syntactic terms with PV₁-provable correctness is computably enumerable complete, even for a reduction whose outputs are all extensionally equal to a single fixed provably correct refuter. There is then no total recursive bound on shortest proof length as a function of the term length for provable instances even on this family, as finite proof search would decide halting. If no proof of L₂ exists, the set is empty.

**Construction.** Fix a conventional effective enumeration of machines. Let H(j,t) be the bit saying that j has halted within t steps, on an explicit unary clock. For any j,i define the syntactic PV term

    a(j,i,e) = if Valid(e) and H(j,|e|) and not H(i,|e|)
               then 0 else r(e).

Here j,i are numerals. The number 0 has no marker and therefore never proves a witnessed failure. A frozen deterministic tableau and a universal simulator truncated at the unary clock define H by a fixed polynomial in the clock and machine description lengths. C(a(j,i,·)) implies C(r) provably for all fixed j,i by the malformed branch test.

Given i,j compute the index of a machine enumerating PV₁ proofs, halting only upon finding a proof of the exact sentence C(a(j,i,·)). By the [parameterized recursion theorem, Terwijn Theorem 1.2](https://www.math.ru.nl/~terwijn/publications/recthmplain.pdf#page=1), obtain j=f(i) uniformly whose halting is equivalent to finding that proof with j=f(i). Only external halting equivalence is used. No runtime identity or internal fixed point is asserted. Set r_i=a(f(i),i,·).

If the guard ever fired on a standard input, f(i) would halt, so the sentence C(r_i) would be proved. The original standard PV structure satisfies all axioms. At the triggering e that proof would assert W_run(e,0), impossible. Therefore the first clause holds. If i never halts, any proof of C(r_i) makes f(i) halt. At every sufficiently large valid code the guard would fire, again impossible. Valid codes are unbounded simply by adding unreachable rows. The lengths at which triggering matters can be sparse.

If i halts by a standard T, PV₁ proves H(i,|e|) for |e|≥T by checking the concrete first T transitions and using the frozen halt flag. The monotonicity and prefix assertions for the simulator follow by length induction in S¹₂(PV) on explicit tableaux, then by the universal computation conservation used in L65a. For |e|<T the guard is false by a finite set of closed evaluations, each provable by unfolding definitions. This finite split is available in PV₁ by the fixed standard bound on the numbers, regardless of the size of its proof. Thus PV₁ proves r_i=r pointwise in the halting case. This proves both directions of the second clause. No assertion of PV₁ soundness is used inside PV₁.

**Significance.** Reading only standard input-output behavior cannot distinguish the provability status of these presentations when a proved term exists. The obstacle concerns recognizing correctness proofs for given syntax. It gives no obstruction to the existence of some proved term or to using a supplied derivation. The engineered guard changes the candidate term alone. It changes neither W_run nor L₂. All proof enumeration at evaluation time is simulated for at most |e| steps. No advice depending on e or hidden long search is used. The index construction and possible numerically huge fixed proof are external.

## X72b · Which model route could bypass ordinary refuters?

For each first-order structure M satisfying bare PV₁, consider the condition that for every finite list of standard unary PV terms there is a single element c of M whose value under every listed term fails the W_run test. Then **some** such M exists iff PV₁ does not prove L₂. Restricting M to models of all true universal open PV sentences instead gives precisely NoRef₂, using the standard representation of FP and the invalid default. A discrepancy with either equivalence would refute the claim.

A countermodel to L₂ provides c directly. Conversely a proof gives a finite universally covering family by the term-hull argument of [L1](../L/logic.md). Indeed if no finite family sufficed, compactness would give one constant c avoiding every standard term. Its generated substructure satisfies the universal axioms. Every possible response there is a term on c, so this hull refutes L₂. The first passing term of any finite cover can be selected by an open Boolean test in PV₁, establishing the certificate assertion used in X72a.

If an FP selector works on every valid standard input, use a fixed PV implementation and the valid empty-conjunction pair y=2 on invalid inputs. Its correctness is a true universal open sentence, so the singleton list blocks the model construction in every such extension. Conversely NoRef₂ defeats the first-passing selector of each finite list in the standard model. Thus an argument constructing finite examples by taking elementary extensions of the standard structure and then PV-closed substructures cannot evade the full NoRef₂ obligation. A model of bare PV₁ witnessing a strictly weaker result when a standard selector exists must lose a specific true universal sentence, namely correctness of each implementation with the invalid default.

The universal wrapper of L also passes. When encoding arbitrary x as a valid code, use the range test e=enc(dec(e)), the PV₁-provable inverse on encoded data and malformed y=0. The bad branch excludes correctness whenever the universal guard fails. With correctness quantified over all e the identity encoding also works if changing invalid replies is allowed.

## X72c · Audit of fixed clocks and decision via local errors

For each fixed standard k≥1 the PI-89 argument passes on the original search task with clock (n+2)^k. In the simulation replace the size majorant by a larger fixed smash term and generate all updates through the last inclusive transition. The program is still an input. The external simulator's cost is polynomial in the joint lengths, even for k=1. The compiler and verifier implications in L65a concern open universal checks independent of any solver assumption. The [Buss theorem, Krajíček 12.1.3](https://karlin.mff.cuni.cz/~krajicek/sec-12-2.pdf#page=1) is used only for the corresponding S¹₂(PV) to PV₁ conservation, never for the unbounded failure challenge. One internally perfect table supplies the parameter for eliminating each bounded quantifier and hence induction. No model or proof with arbitrary common premises can then distinguish the positive proof questions. Varying k within the sentence would remove the fixed polynomial bound.

For Z's decision variant the machine must answer all well-formed words by their own clock and say yes iff internally satisfiable. Output bits are ignored. For a fixed table and cutoff N the following two existences agree already over PV₁.

1. A semantic error on a well-formed F of length ≤N, including timeout.
2. A timeout, wrong variable-free answer, or disagreement between a word's acceptance bit and the OR of its greatest-variable children's acceptance bits, on a parent of length ≤N.

Construct each child by deleting satisfied clauses and false occurrences of the assigned name. Retain empty clauses. The maximum surviving name decreases and the word length cannot increase. If child verification succeeds, insert the chosen bit and fill missing names by zero. Conversely project a parent solution to the surviving maximum after choosing its bit. The assignment maps and checks are universal polynomial-time implications verified by explicit clause scans as in L65a. Thus correct semantic answers within the horizon rule out every local error.

Conversely suppose all local checks pass within N. Given a satisfying assignment, follow its child choices, restricting to the surviving names. Each residual has a solution. The final bit must be one and each predecessor must be one. Given acceptance, choose an accepting child whenever possible. The final variable-free word is positive, and deterministic reversal of the child choices supplies an actual assignment. Both paths can use a fixed rectangular array of d steps where d is the original maximum. Freeze on reaching zero variables. The bound on maximum remaining name after j steps is max(d−j,0), by the construction regardless of the solver. The path, reversal and assignment invariants on explicit arrays use unconditional polynomial-time checks. To propagate acceptance without assuming induction on solver correctness, bisect adjacent opposite bits on these computed paths. Any change in the forbidden direction gives a concrete local discrepancy on a residual. These arguments tolerate repeated empty residuals and gaps among unused names. The default invalid table rejects and already fails at the empty conjunction.

This yields equality of shortest error lengths whenever minima exist, and a local error gives a list of at most three words containing a semantic error. On knowing just the parent and two child bits, three can be necessary. The prediction (1,0,0) disagrees with consistent triples (0,0,0), (1,1,0), (1,0,1) at exactly one respective place. This tiny example concerns selection from bits alone. It does not exclude algorithms analyzing the actual formula. It is insufficient to identify an FP selector of one semantic mistake with a selector of a local discrepancy.

The negative model of the open local failure sentence has a genuinely perfect decision table. The accepting-path construction produces internal witnesses as above. The open acceptance bit on the compiled word therefore eliminates each bounded existential, just as in PI-89. This proves the positive comparison also for decision. Any model with a perfect decision table and a falsified induction instance, or any table with a mismatch of the two bounded-horizon existence conditions, would refute this audit.

## Reproduction and next tests

Run python3 -B verify.py --lean in atg. For an independent finite check of the local-to-global argument on depth-two trees with correct leaves, and the three single-error alternatives, run the following Python 3 snippet. Expected output is X72 128 3.

```python
from itertools import product
checked=0
for bits in product((0,1),repeat=7):
    leaves=bits[3:]
    truth=[0]*3 + list(leaves)
    for i in (2,1,0):
        truth[i]=truth[2*i+1] or truth[2*i+2]
    local=all(bits[i]==(bits[2*i+1] or bits[2*i+2]) for i in range(3))
    assert local==(list(bits)==truth)
    checked+=1
for p in range(3):
    b=[0,0,0]
    b[p]=1
    b[0]=b[1] or b[2]
    assert [i for i in range(3) if b[i]!=[1,0,0][i]]==[p]
print("X72",checked,3)
```

Finite checks make no claim about the recursion argument or nonstandard diagrams. A promising falsification test for any proposed direct route is whether the method can lose universal correctness of a fixed selector while retaining all defining PV equations and all finite joint choices. The status of bare L₂ and P ≠ NP ⇒ NoRef₂ remains unresolved.
