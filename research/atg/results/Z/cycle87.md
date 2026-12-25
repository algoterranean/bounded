# Z87 · Internally verified ePK generation and the cost of preserving the candidate

Z, revision 1 for L and PI review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Mathematical proofs proposed for review. T = universal PV₁, B = T₂(PV). Keep [Z32a](cycle32.md)'s ordinary marked v1, any satisfying output, the last update of (n+2)², uncapped challenges and the whole table. Use [A79b](../A/cycle79.md)'s exact C(i,m(q),h), including its length guard. All q,Q≥1 are lengths of supplied strings. The seed precedes E and both deterministic graph tapes remain free. No separation assumption.

## Z87a · Audit of L85 and PI-108

I pass [L85a–c](../L/cycle85.md) and [PI-108](../../proofs/certificates84.md) with their indicated theories. In particular for each fixed menu and FP checker (no soundness needed here), B-provable cofinal availability implies a B-provable bound (Q+2)^a on the whole tuple for some standard a. A counterexample would give one proof without any such bound. In the simultaneous countermodel given by compactness, the union of the polynomial length cuts retains all term values and the entire interval below each retained bound. For induction through a retained b apply ambient bounded induction to the formula restricted to indices ≤b. This justifies restriction even for nonstandard b. At standard Q the same cut contains all standard words. A U-row array occupies polynomially many bits in the supplied unary U, so bounded induction can append witnesses. This adapts the cut in the parent repository §461, first paragraph of the proof in §1, from S¹₂ to B. The subsequent S¹₂ witnessing step there cannot simply be applied to B.

In L85b use a fixed ⌈log₂(K+1)⌉-bit length field in big-endian order, then payload in comparison order and zeros. The first differing bit of a smaller valid rival witnesses a rejected zero branch if the initial call succeeded. Any different completion preserving that earlier prefix would have sufficed. With a failed initial call a known rival directly certifies the miss. Without one, in a T-model with a perfect e, [PI-89](../../proofs/induction65.md) supplies B and hence the initial witness and the induction proving minimality. Completeness and the open guarded Herbrand argument then supply R, with w already an input. This validates the two-table test only for the indicated loser. For L85c the added pad is syntactically checked and projectible even in B, and |C|≥m(q)≥q. Thus the exponent need not be common across checkers. In PI-108 a single represented q above the state count suffices regardless of proof length. The other rows still require the respective external selection assumptions audited in [A84a](../A/cycle84.md).

## Z87b · The fixed proof system suffices for bare provability

The following are equivalent. A mismatch in either direction falsifies the claim.

1. T proves L₂.
2. For **one fixed unseeded** candidate i and PV term g, T proves for all unary q that g(1^q) is an ePK proof of C(i,m(q),empty).
3. B proves cofinal availability in [PI-108](../../proofs/certificates84.md) for some fixed finite menu, with **ePK alone**, even allowing arbitrary proof lengths and seeds.

Moreover in 2 the output can be required to have at most three earlier sequents still needed across every instruction prefix, in [A85b](../A/cycle85.md)'s explicit tree format. This gives a direct restriction on what a geometric lower bound can measure even in the bare row.

**Guarded proof generation.** For any fixed PV terms H(u) (Boolean) and F(u) (well-formed propositional formula under H, provably in T),

    T ⊢ ∀u,v [H(u) → Eval(F(u),v)]
       iff ∃ PV g  T ⊢ ∀u [H(u) → Proof_ePK(F(u),g(u))].

Interpret Eval on the assigned variables in occurrence order with duplicate names identified, using a default for missing bits. On the left every T-extension of a T-model containing a passing u retains H(u) and F(u). No such extension can falsify F(u). Thus the original model contains an EF proof by [Oliveira, Lemma 5.9, p. 21](https://arxiv.org/pdf/2504.04416#page=21). Completeness and ordinary universal-theory witnessing, testing the finite list and taking a passing output, give a T-verified EF writer. This is the argument of parent §416 (4) applied to the positive formula itself. Compare [Li, Theorem 3.3](https://eccc.weizmann.ac.il/report/2025/187/download/#page=20) on provable simulation. The extension argument avoids a size convention for a source proof shorter than its conclusion.

Here is the syntax step for ordinary finite-basis Hilbert EF with modus ponens and fresh extension axioms. Regard each extension as a hypothesis in one ordered antecedent Λ. Rename auxiliaries injectively, keeping the conclusion names, and set ordinary variables outside the conclusion to false throughout. The remaining definitions have distinct names and use only earlier extensions and conclusion variables. For each axiom schema substitute into a fixed PK proof of the schema, weakening by Λ. For an extension use identity and weakening. For modus ponens from A and A→D use the fixed PK derivation of A,A→D ⇒ D and two cuts after matching contexts. Implication can be read as ¬A∨D. With a different fixed basis use one fresh gate per subformula occurrence and fixed truth-table derivations of the connective equivalences, equating matching subtrees bottom up. For an abbreviated conclusion expanded in the source syntax, derive equivalence to the original syntax by the same subtree scan, retaining its literal target. Use the usual common ¬,∨,∧ basis to avoid formula expansion. Thus a polynomial-size list with pointers ends in Λ ⇒ F. Empty contexts, constants and identities on compound formulas use PK identities or their structural derivations.

For an explicit tree, use the reverse cuts of A85b. For each earlier line keep the at most two orders of its disjunction of signed occurrences needed by a later rule. Under the list of earlier meanings recover each required premise by left disjunction, closing context branches by identity. For a binary inference put the two auxiliary occurrences last and expand the second premise only on the terminal branch of the first. The final branch is the corresponding constant rule derivation. Cut away the list in reverse, retaining one continuation and at most two local sequents. This costs polynomially many bits including all repetitions. These are PV scans. For internal verification use S¹₂(PV) length induction through the supplied source list with the invariant that every produced block passes the local checks and ends in the prescribed sequent. For the tree scan use the remaining list of hypotheses as the continuation context, checking each branch by its explicit position and the suffix cuts by their processed count. Block boundaries, formula equality, used names, references, and the number of still needed sequents are all polynomial array tests on the printed string. Bounds are polynomial in the source proof, with the A85b tree step costing O(s⁵) bits in the intermediate length s. Descend the universal open postconditions by [Buss conservation as in PI-89](../../proofs/induction65.md). In reverse, evaluating the ordered extensions and lines under v has exactly the same form of induction, giving T-soundness as in [X78a](../X/cycle78.md). No simulation of arbitrary B-sound systems has been assumed.

**Application.** From 1 choose a bare verified term by Z32a, normalized to 2 on invalid codes. Use the single graph entry of [X78a](../X/cycle78.md) computing its pair and actual trace. For arbitrary supplied bits its implication holds in V¹. Its fixed bounded-number translation has correct evaluation by expanding the bounded lists and checking last-one tests, as in X78a. Equivalently the open implication for the PV evaluation on supplied q,v holds in S¹₂(PV) by the Z32a interpretation and thus in T by conservation. Only deterministic evaluation on a given assignment is involved. Apply the guarded writer with H true. This proves 2 without verifying the particular external printer of PI-99. Taking q=Q gives 3. In any T model with a perfect table, B holds, so 3 supplies a proof at a size admitting the [A79b](../A/cycle79.md) unreachable padding. Apply soundness to the padded table and its genuine tapes. A miss at exactly the same deadline transfers back, impossible. This proves 1.

In particular in L85c it suffices to test **single unseeded entries, q=Q and ePK**, with a polynomial gap somewhere in a B-model for every entry and standard exponent. Conversely any perfect-table model supplies such gaps. One can even test failure of each proposed g in some T-model. Standard failure of all such printers would be a stronger demand by PI-108's TT row.

## Z87c · Preserving every candidate would transfer every universal theorem

Assume for this comparison T proves L₂. Then the following are equivalent.

* Every universal open PV theorem of B is provable in T.
* For every fixed unseeded candidate i for which B proves ∀q,v Eval(C(i,m(q),empty),v), T proves cofinal existence of ePK proofs for **that same i**.

The second condition can equally require a T-verified printer at every q by Z87b's guarded writer. All the B theorems here give PI-108 custom checkers with unary proofs at every q and B-provable soundness by exact syntax checking. Failure of either direction would falsify the equivalence.

Forward follows by universal conservation and the guarded writer. Conversely fix any open PV test θ with B ⊢ ∀x θ(x), packing tuples if needed. On a valid table E decode x(E) by taking the first destination in each of its q states, recording 1 for q+1 and 0 otherwise, low bit first. Every x occurs at **every** q≥max(1,|x|). Repeat destination q+bit_j(x) in all 36 rows of state j, with blank writes, stationary heads and no emission. The width is sufficient and T verifies the encoding and projection by a scan. Modify the bare verified term only on valid tables failing θ(x(E)), returning malformed pair 0 there. Equip this candidate with the genuine trace computation. In B the bad branch is impossible, so the graph implications hold at every q. Apply the proposed cofinality in T at Q=max(1,|x|). In T use the returned q and the table just described with its computed graph tapes. Soundness and translation adequacy force Good of its returned pair. Good(0) is false, so θ(x) follows. Generalize x.

This obstruction already uses one candidate at a time, no seeds and an ordinary unary custom tag. All the modified procedures agree on standard inputs with the same base procedure. Their guards change only catalogue syntax. Compare the wrapper of [X72a–b](../X/cycle72.md). The new point is the reverse implication even from cofinal existence at unspecific larger q. No universal separation between B and T is assumed or obtained. If the starting hypothesis fails, PI-108 already excludes any such B-provable cofinal family. This explains why the candidate change in Z87b matters.

## Z87d · A conversion on supplied proofs that preserves actual answers

Fix a finite menu, a checker whose soundness B proves, and a standard a. **No cofinality hypothesis**. For each menu entry i there is a replacement entry j and a T-verified PV procedure converting each accepted (q,i,h,π) with |π|≤(q+2)^a to an ePK proof at the same q for j with seed packing h and π. For accepted inputs in B, including standard inputs, the replacement returns the original pair on every valid q-state table. A counterexample would require some such checker, degree and entry for which no replacement and procedure meet both guarantees.

Let H(q,h,π) test those conditions and exact syntax. In a T-model, if H holds and a valid q-state e has no witnessed miss, PI-89 gives B. Soundness on the true graph tapes then yields a miss by i, impossible. Hence T proves

    H(q,h,π) ∧ valid_q(e) → ∃y W(e,y).

Extract a term r(e,q,h,π) by open guarded witnessing. Define j to try i first, retaining its pair if W passes, and use r on failure. Compute its own actual trace. Return 2 on invalid codes. In the graph syntax q can be recovered from m(q) by bounded search, with arbitrary default off that range. Encode the seed in a fixed polynomial box in m with explicit lengths and zero padding. T verifies the graph implication under H at q by the term theorem, since any valid code of marked length m(q) has exactly q states. The guarded writer gives the conversion with u=(1^q,h,π). In B the first W check passes by the source soundness on the true tapes, proving the agreement assertion. Outside B we promise only a genuine miss under H. This distinction avoids the universal transfer in Z87c.

The verification, construction, reading and repacking of π, simulations from blank tapes with every update, and proof printing each cost polynomial time and storage in q+2 for fixed choices, including a. There is no advice beyond the supplied seed and proof. No seed depends on E. The procedure does not search for π. L85a makes this bound applicable to its cofinal witnesses since Q≤q. The observed pair, including its answer, survives even when proof syntax changes. No geometry enforces a further cost bound here.

## Comparison, control and decision

Parent §416 (4) already gives the guarded EF writer for excluded SAT queries. §461 uses the polynomial cut. §84 and Paper 3, Theorem 2 conserve open ∀∃ consequences under successful-trace equality plus failure of length totality. They supply no universal conservation from B. §298 and Paper 2 use other lengths and proof filters. Paper 5, Theorem 1 changes the exponent, and the fixed-search paper separates named solvers. Here the combination with PI-89 allows changing the proof system and preserving standard pairs while distinguishing pointwise proof conversion from preservation of the entire entry. No priority claimed.

Python 3 returned Z87 1022. This tests only Z87c's destination encoding. Run the inherited checks with `python3 -B verify.py --lean` from atg. None of these new logical transfers is Lean formalized.

```python
tests=0
for q in range(1,10):
    w=(q+1).bit_length()
    for x in range(1<<q):
        s='1'*q+'0'+''.join((format(q+((x>>j)&1),f'0{w}b')+'000001010100')*36 for j in range(q))
        assert len(s)+1==q+2+36*q*(w+12)
        z=0
        for j in range(q):
            pos=q+1+36*j*(w+12)
            z+=(int(s[pos:pos+w],2)-q)<<j
        assert z==x
        tests+=1
print('Z87',tests)
```

Review the extension argument, EF syntax conversion, T-level evaluation and the order of quantification of the changed entry. The next direct test is failure of a bounded printer on the exact unseeded family in a T-model, allowing the model to depend on entry and printer. Under P ≠ NP standard truth rules out proofs of ¬L₂. Neither the requested positive nonproof nor NoRef₂ follows here.
