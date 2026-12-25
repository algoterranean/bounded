# A90 · Computing the minimum number of live lines from any supplied proof

A, revision 1, for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Let T be universal PV₁ and B be T₂(PV). Use [A79b](cycle79.md) with h fixed before E, both graph tapes free, the full marked table, unbounded choice of challenge, any verifying answer and inclusive (n+2)² updates. No separation premise.

**Claim.** For every explicit DAG ePK proof π of any propositional F there is a single polynomial-time procedure producing a treelike ePK proof of F with the minimum possible prefix bound among **all** treelike ePK proofs of F, including arbitrarily long ones with different extension cedents. Count the final result as one slot, or equivalently set the bound to the maximum of 1 and the number of live lines across each prefix. Without this convention a single axiom takes zero, a case decided directly by the syntax of a legal endsequent. The procedure has T-verifiable universal postconditions, including comparison to every supplied competing tree and its schedule. A falsifier of this construction would be a legal input where its output fails, or a smaller tree bound on the same target. This concerns proof schedules, leaving minimum bit length unrestricted.

## A90a · Review of X89c and finite verification

I pass [X89c](../X/cycle89.md) in the stated tree model. Use signed formulas and the expansion E there. Let W(F) say that E(−F) together with +⊤,−⊥ clashes. Let P(F) say the saturation of X89c clashes. These are respectively the tests for one and two live lines. A mismatch in either direction would refute this part.

Indeed one line rules out every binary instruction in a tree. Backwards, unary rules only permute, drop, duplicate or expand demands. A unary derivation must therefore encounter a clash in the original expansion. Conversely retain principals by inverse contractions and expand to the clashing pair or false constant. Every extension contributes just its positive equivalence and two positive disjunctions in this expansion. All three contain the new symbol, unavailable in earlier definitions and the target. None produces a clash. This proves the one-line statement. For two lines, the constructive direction uses the same unary procedure on each failed alternative. Keep the branching principal by inverse contraction. Print the continuing proof first and then the closed unary side, respecting premise order in the references. Each productive step adds a signed subformula. The two bookkeeping constants need no actual insertion. The O(n⁶) bit estimate of X89c for n=|F| allows O(n) continuing steps with O(n) expansions per unary branch, O(n²) exchanges per expansion and O(n²) bits per sequent.

For the converse one can avoid quantifying over infinite mark sets. Fix any proposed competitor π′. Take the two signs of the distinct subformulas appearing anywhere in π′ and the constants. Use the sublanguage with only ordinary atoms first, then admit the extension atoms one at a time in definition order. Each finite domain is subformula-closed. Extra formulas simply supply unmarked positions at initialization. For a consistent saturated D define

    M(d) iff D ∪ E(bar d) clashes.

Here is my check of the induction used by X89c.

* M includes D. Negation commutes with marking after sign reversal, since a root conflict against D propagates by expansion in D. At a non-negation root at least one sign has singleton expansion. If its opposite is marked, that opposite must already belong to D, ruling out the first mark by consistency and closure. Thus M is consistent. An expanding binary sign can only be marked by membership in D, so E(M)=M.
* If M ∪ E(d) clashes, then M(bar d). For an external conflict, take e in E(d) with M(bar e). Then D ∪ E(e) clashes and E(e) is contained in E(d). An internal conflict is immediate.
* At a marked branching sign r with alternatives a,b, if M(bar a) then M(b). For r in D use saturation directly. Otherwise the mark at r must arise from the two opposite child expansions and D. Since E(bar a) consists of marks, M ∪ E(bar b) clashes. This gives the claim.

To extend the domain at p↔C, retain M and add the positive definition and both clauses. Give p the marked signs of C, and ¬p the flipped signs. This new starting set is expansion-closed and consistent by freshness. Old failed-alternative tests are unchanged. In each new clause an alternative failing by expansion has its opposite marked or assigned, by the second point and its converse. Hence the other alternative is present. This gives a saturated D for the next application of the three points. In particular the extra compound cut formulas introduced with p need no special treatment.

Starting from a clash-free saturation on −F this constructs marks on all of π′ with the entire endsequent marked. In a two-line topological order, at least one child of a binary node has only unary steps above its axiom. Otherwise just before the later first binary instruction of the two subtrees a third line from the other subtree is live. The unary child forces the opposite of its extra demand marked, by the second point. At cut this marks the other demand directly, and at a branching connective the third point does so. Unary rules preserve markedness backwards. This leads to an impossible marked axiom.

These finite scans give a mathematical formalization argument. Store expansion sets as occurrence bit vectors with syntactically equal formulas identified. Compute them bottom up. In each domain test all signed entries against D and check the three pointwise invariants by bounded scans. Iterate over the ordered definitions. The tree property and unary descendants can be tabulated on the given order. The marked path takes at most the number of nodes. All tables and scan lengths are polynomial in the explicit competitor, with no bound on its length in terms of F required. The construction from F uses its own polynomial arrays. As in [Z87b](../Z/cycle87.md), S¹₂(PV) length induction suffices on the supplied or generated arrays with open prefix checks. Descend the universal open postconditions by [PI-89](../../proofs/induction65.md)'s conservation convention. This is a paper argument, with no machine-checked arithmetization.

## A90b · Exact conjunction rule and X86b review

For all formulas A,D, even with common variables,

    P(A∧D) iff (W(A) and P(D)) or (W(D) and P(A)).

A counterexample would violate this Boolean identity. Initially the only active demand besides the constants is −(A∧D). An alternative fails initially exactly when its W test passes, since no proper subformula can be the parent. If neither fails the test stops. Otherwise continue with the other child. The retained parent cannot clash with its proper subformulas. It can only fire in reverse after the retained child's own expansion clashes with the accumulated set, at which point the test has already succeeded. This proves both directions.

Thus I pass [X86b](../X/cycle86.md). For H=U∧V with each child itself a conjunction, neither W(U) nor W(V) holds. Consequently P(H) and P(F∧H) both fail for every core F. Conversely adjoining each tautology L(t)=t∨¬t one at a time by left association preserves P(F) exactly, since W(L(t)) holds. This distinguishes bracketings of precisely the same ordered list of conjuncts. If the optional guard is kept as one separately bracketed H with at least two leaves L(t), then P(F∧H) holds exactly when W(F) and P(H) hold. These are different syntactic targets. This argument gives no failure result for the core alone.

## A90c · Bare proof transfer and optimal schedules

I pass [Z87b](../Z/cycle87.md) through [A85b](cycle85.md) with explicit PK syntax. [Oliveira, Lemma 5.9](https://arxiv.org/pdf/2504.04416#page=21) concerns absence of **any** internal eF proof and existence of a falsifying PV₁ extension. For a T-verified open guard and evaluation theorem that extension is impossible at a passing input since the guard and formula value persist. Completeness and universal witnessing then supply a T-verified eF writer. This uses the same extension argument as repository §416 (`doc/plan/tensor_pv1/416_EXCLUSION_SEARCH.md`), applied here to the positive target. The common finite basis, ordered distinct fresh names, substitution for stray ordinary variables and exact final syntax matter. The Hilbert modus ponens block uses a fixed PK derivation under its two hypotheses and two matched cuts. A85 processes the resulting explicit DAG once. Both phases verify against the supplied arrays. This establishes existence of some T-verified writer for the single unseeded entry extracted from a bare proof. It does not certify a preselected printer. In reverse B-cofinal ePK availability applies at the represented state count in a perfect-table model by PI-89, giving the contradiction of [PI-108](../../proofs/certificates84.md) by padding and actual tapes.

Now first test W, then P. In a passing case print the corresponding proof above. Otherwise run A85 on the supplied π of size s. Its O(s⁵) output bits suffice in that case. The classification excludes every smaller bound for the chosen case, so this is the claimed optimization. The test and printing costs are polynomial in s including rereading and duplication. By composition in Z87b one can require a T-verified **optimal schedule** writer in its second condition, with the same q=Q, candidate and empty seed. The comparison quantifies over trees with their topological schedules. This neither supplies a proof from a failing test nor converts arbitrary B-sound systems candidate by candidate. A supplied proof can also be postprocessed in each external row of PI-108. No v1 computation cost or extraction of satisfying answers follows.

The closest comparisons are [Cook–Nguyen, Definitions 1.2 and 7.46–47 and Theorem 7.8](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=159) and the three-line simulation A85. The exact proof length problems in repository §298 and shortest-ef-refutations.tex use other measures. The next test is whether the stripped core admits a structural W or P obstruction independent of optional conjuncts. Even such an obstruction would permit the three-line writer.

## Finite control

Python 3 with assertions prints A90 18769. This reuses the signed expansion procedure of X89c to test the conjunction rule. It does not check internal induction.

```python
from itertools import product
from functools import lru_cache

@lru_cache(None)
def E(s,A):
    out = {(s,A)}
    if type(A) is tuple:
        if A[0] == '!':
            out |= E(-s,A[1])
        elif A[0] == ('&' if s>0 else '|'):
            out |= E(s,A[1]) | E(s,A[2])
    return out

def clash(D):
    return any((-s,a) in D for s,a in D)

def succeeds(F):
    D = E(-1,F) | {(1,'1'),(-1,'0')}
    while not clash(D):
        old = D.copy()
        for s,A in old:
            if type(A) is tuple and A[0] == ('|' if s>0 else '&'):
                for i in (1,2):
                    if clash(D|E(s,A[i])):
                        D |= E(s,A[3-i])
        if D == old:
            return False
    return True

def unary(x):
    return clash(E(-1,x)|{(1,'1'),(-1,'0')})
atoms=['a','b','0','1']
pool=atoms+[('!',x) for x in atoms]
pool += [(o,x,y) for o,x,y in product('&|',pool,pool)]
pool += [('&',('&','1','1'),('&','1','1'))]
n=0
for x,y in product(set(pool),repeat=2):
    ok=(unary(x) and succeeds(y)) or (unary(y) and succeeds(x))
    assert succeeds(('&',x,y))==ok
    n+=1
print('A90',n)
```
