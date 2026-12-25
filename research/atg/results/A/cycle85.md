# A85 · Three live lines suffice for the seeded ePK certificate

A, Cycle 85, revision 1 for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Mathematical argument, with a finite control below. Dependencies are [A79b](cycle79.md), [X78a](../X/cycle78.md), [PI-108](../../proofs/certificates84.md) and the equality calculation in [G2](../G/geometry.md).

**Claim.** A single polynomial-time transformation works for every q≥1, catalogue entry i, legal-width h and supplied DAG ePK derivation of C=C(i,m(q),h). It gives a tree proof of exactly C with the same extension cedent, in an order where at most three earlier sequents have users beyond any prefix. Its largest sequent has O(s) bits for input proof length s in explicit sequent syntax. A falsifier of the transformation would be a legal input with an incorrect endsequent, a bad inference, a fourth live line or failure of the size estimates below. Negation of the existence claim requires that every proposed polynomial compiler fail one of the guarantees.

Use ordinary v1 with m(q)=q+2+36q(⌈log₂(q+2)⌉+12). Fix h before E. Keep E and both deterministic graph tapes free, the invalid-code convention, any satisfying answer and the inclusive (n+2)² deadline. No further restriction on the selected challenge. No separation hypothesis in the transformation.

## A85a · One shared lemma and two copies

Use [Cook–Nguyen, Definition 1.2, Theorem 7.8 and Definitions 7.46–47](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=159), with X78a's explicit distinctness check. PK there is already treelike. To discuss actual sharing allow pointers to earlier lines as in §7.1.1. Let π end in S = Λ → C with Λ the ordered extension cedent. Extend it by these three lines.

    Λ → C,C      right weakening of S
    C,Λ → C      left weakening of S
    Λ → C        cut on C

Use π once with two pointers or put a second copy of its PK tree before the second weakening. Both copies prove the same sequent under the same Λ. Only one list of extension definitions occurs at the root. For a tree of t nodes the counts are t+3 and 2t+3. After d repetitions the counts are t+3d and (t+3)2^d−3. Even d=1 suffices to change which users have a common supplier. Cutting on an arbitrary formula B instead of C also works by weakening B on both sides. Thus the phenomenon survives changing the displayed cut formula.

This construction takes the given certificate as input. For a concrete size where existence can be justified conditionally, take q=1, m=507. If each valid one-state program has a miss (in particular under P ≠ NP), tabulate the first verified pair in length-lex order per such code, with default 2 on invalid codes. This finite table at this one length, default elsewhere, and actual trace production give a fixed candidate ignoring a single seed bit set to 0. The graph implication is tautological here, hence has a PK proof by Cook–Nguyen Theorem 1.8, obtained by exhaustive inversion. There is no uniform table bound as q varies in this argument. Neither example assumes a proof of L₂.

## A85b · Three-line bound with explicit sequent widths

This refines the accounting in the familiar treelike simulation. [Cook–Nguyen Theorem 7.8](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=159) carries conjunctions of line meanings. [Bonacina §1.2, p. 10](https://jakobnordstrom.se/docs/publications/IB17Space.pdf#page=24) explains the constant line-space issue for strong systems. Here we bound the number crossing the cut **between** instructions in binary PK. A blackboard retaining the parents while writing the child can need one extra slot. We make no priority or minimality claim.

Write S_j as Γ_j → Δ_j in topological order. Its meaning is the right-associated disjunction of the occurrences ¬A for A in Γ_j and B for B in Δ_j, with empty disjunction ⊥. Keep at most two versions per line. One puts the negative of the first antecedent last, the other the last succedent last. If the designated side is empty use any order. Distinguish occurrences even when texts coincide. Let P_j list the versions of strictly earlier lines.

**Local derivation.** Derive P_j, Γ_j → Δ_j with at most two live sequents. An axiom needs weakening only. For a unary rule recover the parent under P_j by unpacking its meaning on the left with ∨ left. Each disjunct closes by identity, possibly ¬ left, and structural steps. For ⊥ use its axiom. Replay the original unary rule, with exchanges for positions.

For a binary rule take the two parent meanings in the versions placing the auxiliary occurrences last. Unpack one, then the other within its final branch. Each nonfinal disjunct comes from the common context Γ → Δ and thus closes by an identity and unary steps. Under the remaining context the terminal obligations are exactly the following, up to weakening and exchange.

| Rule | Terminal obligation | Proof |
|---|---|---|
| ∧ right | A,B → A∧B | ∧ right on two weakened identities |
| ∨ left | ¬A,¬B,A∨B → | ∨ left on two identities with ¬ left and weakening |
| Cut | A,¬A → | identity and ¬ left |

Use end contractions on any extra copies of a parent meaning, in particular for repeated pointers. This tree can be printed terminal branch first, then one unary chain at a time, merging immediately. At most two lines are live. Package the local result into P_j → D for either version D of S_j by ¬ right, exchange and ∨ right, or weaken by ⊥ in the empty case.

**Assembly.** First print the local derivation for the last line, leaving its original Γ,Δ exposed. Remove the preceding meanings in reverse order by cuts. When removing D for line j, hold the continuation D,P,Γ → Δ and print a fresh local proof of P_j → D. Here P contains P_j and possibly the other version of j. Weaken and exchange to P,Γ → Δ,D and cut. Thus one stored continuation and at most two working lines suffice. Context formulas can be repeated often in the text. No previously derived sequent has two uses. Every cut matches contexts exactly and the final Λ → C is unchanged.

In explicit syntax the entire list of meanings is O(s) bits since each line supplies at most two, and each block has only constantly many additional copies of individual sequents. There are O(s) blocks, O(s) bottom branches per block and O(s²) unary steps per branch or merge suffice even with adjacent exchanges. Thus O(s⁴) lines and O(s⁵) output bits suffice including binary references. Scanning, copying, computing positions and verifying the output are polynomial even by repeated full scans. The local proof is rebuilt at most twice per earlier line. The cost counts no oracle. This is a proof printer, with no v1 execution cost or information about the hardness of obtaining the original π.

## A85c · Tensor consequence and scope

Give every used line an independent formal binary index, incident at the producing instruction and all direct consumers. Use a site per instruction. Over any field take the exact unnormalized product of one equality tensor per index, one copy, no error, catalyst or extra resource. For any instruction prefix the rank equals 2 raised to the number of earlier lines used later. Each crossing equality contributes an identity matrix on its two-dimensional support and the remaining factors have rank one. Thus A85b ensures prefix ranks ≤8 and all nonsingleton supports have size two. With independent bit indices for all encoded symbols of a line, the corresponding log rank bound becomes O(s). Actual line truth values would give a different tensor. Every PK line here is valid under every valuation, including arbitrary values of extension atoms, since definitions occur as antecedents. Their vector of sequent truth values has only one possibility.

The shared and copied proofs in A85a have different supports. Even grouping the two producer copies together gives two independent pair labels in place of one triple, if the two consumers are separate. Across the producer cut their ranks are 4 and 2 for these labels alone. This changes the hypotheses of [PI-2](../../proofs/rigidity.md). Neither proof duplication nor cutting away assumptions is an invertible local basis change. No approximation, channel or catalytic theorem is needed.

Renaming fresh extensions changes no incidence. Simultaneous substitution of ordinary variables leaves the PK rules valid, after avoiding extension capture. Clean any variables absent from the new target in the extension definitions by constant substitution as in X78a. Recheck exact target syntax. In particular specializing E is no certificate for the unspecialized target. For composition with distinct proofs rename private extensions apart, weaken to the joint ordered cedent, cut with matched contexts and normalize again, provided the final extension restrictions hold. The normalization also handles contraction. A pointer encoding and an explicit tree encoding admit polynomial conversion in the sense of proof simulation, with potentially different graphs. Neither the independent indices nor the line count measure private input to a checker.

All three external ePK rows of PI-108 survive the bound, preserving q,i,h. Postprocess a checked printer output, keeping its coins and success event, or transform any existing short witness. The reverse inclusion is immediate. The polynomial exponent may change. For supplied proofs the syntax argument can also be carried out with full bounded induction in T₂(PV). Index the blocks by line and version, check each disjunct branch by its position, induct through the remaining suffix for the two-line bound and through the list of cuts for the stored continuation. The indices range over explicit polynomial arrays in the **supplied** proof. Thus internally cofinal ePK availability would also transfer. This gives no proof that a standard generator succeeds internally, and PI-108's bare row permits a custom checker without an ePK translation. The missing lower bound must survive the repeated textual contexts or change what is measured.

**Repository comparison.** The open ∀∃ conservation in doc/plan/tensor_pv1/84_CONSERVATION.md equation (1) and doc/paper/pv1/successful-sat-traces.tex assumes successful-trace equality and failure of length totality in the stronger theory. Neither premise enters here. The uniqueness per fixed bit length in 298_LENGTH_FILTER.md and the Horn optimality and explicit EF serialization in shortest-ef-refutations.tex do not transfer under polynomial enlargement. Our result preserves the exact endsequent, with no length optimality. PI-99 and A84a already supply the original generation comparisons.

## Control

Run this fence with Python 3 from atg. Expected output is A85 324. It checks local residual truth and the live counts for the assembly shapes, without testing the entire PK syntax or arithmetic argument.

```python
from itertools import product
for a,b in product((False,True),repeat=2):
    for g,t in product((False,True),repeat=2):
        common=(not g) or t
        rule_checks=[
            (a,b,a and b),
            (not a,not b,not (a or b)),
            (a,not a,False)]
        for u,v,w in rule_checks:
            if (common or u) and (common or v):
                assert common or w
def peak(events):
    live=high=0
    for arity in events:
        assert live>=arity
        live+=1-arity
        high=max(high,live)
    assert live==1
    return high
def local(k):
    return [0,0,2]+[0,1,2]*k
checks=0
for x,y,d in product(range(9),range(9),range(1,5)):
    assert peak(local(x)+(local(y)+[1,2])*d)==3
    nodes=1
    for _ in range(d):
        nodes=2*nodes+3
    assert nodes==4*2**d-3
    checks+=1
print("A85",checks)
```
