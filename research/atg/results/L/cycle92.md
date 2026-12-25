# L92 · A finite obstruction using proofs about one program

L, revision 1 for PI and Z review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [claim template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Use universal T = PV₁ and [Z32a](../Z/cycle32.md)'s marked v1. State counts are represented by lengths. A valid table e sees the formula alone and may emit any verifying answer through the last update at (n+2)². The proposed pair y in W(e,y) is marked. Invalid e have witness 2. There is no cap in L₂. Write P(e) for ∀y ¬W(e,y). All results below are paper arguments, with no separation premise unless specified.

## L92a · Audit of [Z87b](../Z/cycle87.md)

**Pass.** T proves L₂ iff one fixed unseeded entry i has a PV term g such that T proves its ePK output is a proof of [A79b](../A/cycle79.md)'s C(i,m(q),empty) at every exact q≥1. Equivalently full bounded arithmetic B = T₂(PV) proves cofinal availability of such ePK proofs for a finite menu, allowing seeds and arbitrary proof lengths. A disagreement in either direction would refute the claim.

For the forward direction, in the term hull of any input e at least one term must return a W witness. Compactness gives a finite list with T-proved covering disjunction. Select by a PV scan, normalizing the invalid case. No parameter beyond e is available. The resulting PV term and the actual trace computation have bit-recursive graphs by [Cook–Nguyen, Lemma 8.39](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=197) under the [L72](cycle72.md) interpretation. On a supplied valuation evaluate the fixed bounded-number syntax by expanding each list, checking masked lengths and last-one tests. The antecedent of the graph implication accepts only tapes agreeing by bit recursion with the true results. Hence every valuation passes, including incorrect tapes, the outer marker convention and the fresh tautological conjunct. This evaluation on given inputs has a universal open PV postcondition by length induction in S¹₂(PV) and conservation [Oliveira §3.1](https://arxiv.org/pdf/2504.04416#page=6).

For any such formula-valued PV term F(u) and any open guard proved to imply its well-formedness and truth on all valuations, a passing u in a T-model forces an internal EF proof. Indeed [Oliveira, Lemma 5.9](https://arxiv.org/pdf/2504.04416#page=21) gives a falsifying T-extension in the absence of such a proof. The guard and F(u) are preserved there. Number variable names densely before the application and translate assignments by occurrence scans, retaining the same value on every repeated name. Completeness gives a theorem ∀u∃p (guard → Proof_EF(F(u),p)). The open matrix allows [Oliveira, Theorem 3.1](https://arxiv.org/pdf/2504.04416#page=6) followed by first success. This reproduces parent repository §416 (4), applied here to a free-program graph implication.

I checked the syntax transfer with common ∧,∨,¬,0,1 basis. Rename extension variables first so they are distinct and fresh from the original target, invert the target renumbering, and substitute zero for stray ordinary atoms. Keep each fresh definition once in ordered antecedent Λ. Identity with weakening handles a definition, substitution into a fixed PK proof handles a Frege schema. For modus ponens cut Λ ⇒ A against A,¬A∨B,Λ ⇒ B and then use Λ ⇒ ¬A∨B. The local two-hypothesis rule is ∨ left on identity and a complementary pair after weakening and exchange. Shared contexts, contraction and occurrence ordering remain explicit. The A85b transformation on this list cuts away earlier line meanings in reverse, closing context branches by identity and opening a binary second parent only at the terminal auxiliary of the first. Two local live lines and one continuation suffice. All branch and suffix offsets and local checks have polynomial list bounds. Length induction on these output scans followed by universal conservation suffices as in [L89](cycle89.md). This uses the extra freshness check in [X78](../X/cycle78.md). The literal final target remains unchanged. The writer may differ from any preselected external generator.

Take q=Q to obtain cofinality. In reverse a perfect e in a T-model gives B by [PI-89](../../proofs/induction65.md). Pad to the returned q by moving the halts and adding unreachable states. Under the true tapes and this program, ordered-definition evaluation and line induction give an actual W witness, contradicting unchanged native execution. No universal conservation from B is used.

## L92b · When perfection survives extension

Let Dec assert that every propositional formula has a satisfying assignment or an EF proof of its negation, with no proof-length restriction. Put E=T+Dec. This is the EF-completion axiom of parent §638, using formulas with explicit wire constraints for gates. For each valid e and represented unary b≥2 let D(e,b) be the propositional formula saying that there is **no** marked y of length at most b with W(e,y). More precisely D is the negation of the conjunction of deterministic gate constraints and a positive output, with b free bits for y read as a number, allowing leading zeros. Include b dummy tautologies in the conjunction so the formula length is at least b. The two implications between a falsification and a W witness in range have T-verified PV conversions by [L65a](cycle65.md)'s gate scan. Their construction and checks cost polynomial time and space in |e|+b. In particular b bounds pair length and leaves the deadline on each formula unchanged.

**Proposed theorem.** For every M satisfying T and every e perfect in M, the following conditions are equivalent. A model satisfying only some of them falsifies the assertion.

1. M satisfies Dec.
2. For every represented b≥2 in M there is an EF proof of D(e,b) in M.
3. Every cofinal T-extension of M retains P(e).
4. Every cofinal T-extension agrees with M on all bounded formulas with old parameters.

Here cofinal means each new word has length bounded by an old represented length. For 1→2 apply Dec to the positive constraint conjunction and use perfection. For 2→3 bound any proposed new miss by an old b and evaluate the old proof in the extension. EF soundness with a supplied valuation follows by deterministic evaluation of the ordered definitions and then all lines. For 3→4 the PV tests eliminating a fixed bounded formula by PI-89 are the same on both sides because they use exactly the old e. For 4→1 a missing decision on a formula F would permit a T-extension gaining a satisfying assignment, by Lemma 5.9 on ¬F. Keep only the PV hull of M and the assignment, which suffices by the open test. The assignment has length polynomial in an old parameter, so this extension is cofinal. This contradicts bounded agreement. No assumption that an arbitrary EF completion preserves the program was made.

## L92c · A constant bound on the number of successive exclusions

For standard k≥1 call the following a length-k sequence. Use one valid e throughout, represented unary horizons b₀,…,b_{k−1}, and EF proofs pᵢ of D(e,bᵢ), requiring

    b₀ ≥ |e|+2,        bᵢ₊₁ ≥ (2+bᵢ+|pᵢ|)².

Use marked lengths. The horizon depends on the size of the preceding proof. There is no promise that a proof is short or findable. The entire supplied tuple has an open polynomial-time check for fixed k, including every proof and unary encoding.

**Proposed theorem.** E proves L₂ iff for some standard k, T proves the universal open exclusion of every length-k sequence. A failure means one side holds without the other. No TT, choice of a candidate refuter or probabilistic premise enters.

If E has a perfect-table model then L92b supplies each next proof and the horizon is obtained by a PV operation. Thus no such exclusion is provable. Conversely suppose all the T exclusions fail. By compactness obtain a single T-model with a common e and an externally infinite list satisfying every finite prefix. Take the substructure on words of length ≤bᵢ for some standard i. It is PV-closed because successive squaring eventually dominates every fixed polynomial, with b₀≥2. The proofs pᵢ belong by the next horizon and pass the open checks in this structure. Thus e is perfect there. For every smaller represented b one can use any larger listed horizon to rule out a miss in every cofinal extension. Consequently 3 of L92b applies. The substructure satisfies E and refutes L₂.

In particular the existence of arbitrarily long **standard** sequences suffices for direct T nonproof. A single arbitrarily large proof at one small horizon is insufficient for this argument. The same criterion in arbitrary T-models targets E nonproof. This direction could be strictly stronger than T nonproof. Under P ≠ NP, soundness and standard truth exclude the negative proof in either theory.

## L92d · Consequences at ordinary and nonstandard sizes

**Conditional theorem.** Suppose E proves L₂. Fix k given by L92c. If the standard polynomial horizon [PB₂](../Z/cycle78.md) fails, then for every integer d,R≥1 there are arbitrarily large standard valid e with the following property. Put m=|e|, b₀=m+2, bⱼ₊₁=bⱼ^(2d+4) and use the first kR horizons. All D(e,bⱼ) are tautologies. In every consecutive block of k horizons some D(e,bⱼ) requires EF proof length greater than bⱼ^d. A fixed d,R and bound on the qualifying table sizes would disprove the conclusion.

Indeed PB₂ failure gives a table with no miss up to the last horizon, a fixed polynomial in m+2. The marked lengths differ from raw lengths by one. Increasing the fixed power absorbs this difference and excludes any finite list of small tables with misses. A perfect standard table is already incompatible with sound E proving L₂. If all k proofs in a block were short then (2+b+b^d)²≤b^(2d+4) for b≥2 gives a prohibited sequence. Since b≤|D(e,b)|≤(b+2)^c for fixed c on these inputs, varying d would yield superpolynomial EF lower bounds on this particular family. No such lower bound is established here.

**Internal consequence.** Under E proving L₂ but T failing to do so, *every* perfect-table T-model contains a bounded exclusion D(e,b) true there with no internal EF proof of any represented length. Choose proofs successively starting at |e|+2 and taking equality in the recurrence whenever possible. A missing proof occurs within k steps. A cofinal extension can then gain a genuine bounded miss by Lemma 5.9. Padding the internally true D with arbitrary tautological conjuncts preserves proof absence, since a fixed Frege derivation projects back. This is an internal statement about those models only.

### Precedents and checks

The parent repository at doc/plan/tensor_pv1/ has §416 on guarded EF generation, §628 on short-proof extensions, §638 on preservation of two bounded blocks and §653 on feedback via proof lengths. The perfect parameter in L92b lets one handle all bounded formulas. In L92c there is only one sequence of deterministic gates about a fixed table, without student strategies or a binary disjunction assumption. [PI-108](../../proofs/certificates84.md) examines proofs of a candidate's positive correctness. Here D excludes every miss within a specified horizon for one table. No priority assertion. PI-97 remains a reproduction.

Run `python3 -B verify.py --lean` from atg for inherited controls. The Python 3 check below tests the numerical domination only. Neither application of compactness is formalized. Review the cut closure, arbitrary proof lengths and cofinal restriction. The next test is to construct increasingly long positive certificates in T-models, or weaken Dec while retaining a closed cut. P ≠ NP alone supplies no such construction.

```python
checks = 0
for b in range(2,130):
    for d in range(1,17):
        assert (2+b+b**d)**2 <= b**(2*d+4)
        checks += 1
print('L92', checks)
```
