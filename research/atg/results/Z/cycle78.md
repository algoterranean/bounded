# Z78 · Full clocks in a length cut

Z, Cycle 78, revision 1. Proposed proofs for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [PI-95](../../proofs/clocks73.md), [Z72](cycle72.md), [X74](../X/cycle74.md), [PI-81](../../proofs/ascent57.md). Use the ordinary v1 table, including nonstandard program codes, arbitrary verifying outputs and the inclusive final update. No separation assumption is used.

## Comparison points

In the parent repository, Paper 5, `doc/paper/pv1/conditional-independence.tex`, uses a first-halt record with degree 1+ℓ(m). Its padding proposition excludes full padding for **one fixed program** in a unary-generated model under P ≠ NP. Its standard-degree case uses a standard failure for that program. This step would be invalid for an arbitrary nonstandard program. The successful-prefix replay of PI-97 has that earlier precedent. The withdrawn timeout construction discussed in `doc/plan/tensor_pv1/05_STRATEGIES.md` shifts the burden of supplying the long record to the other party.

In `doc/plan/tensor_pv1/84_CONSERVATION.md` and `doc/paper/pv1/successful-sat-traces.tex`, Theorem 2, the starting structure is an arbitrary PV₁ model. Coding old parameters into one word yields an extension admitting successful first-halt records and failure of length totality, giving conservation for ∀∃ open matrices. That extension has polynomial height. Here we start **assuming a full-clock solver in the model**, keep its original code and exponent, and preserve bounded matrices by an initial cut. We do not obtain a full solver from arbitrary PV₁ models. Compare [Oliveira, §5.1.2](https://arxiv.org/pdf/2504.04416#page=17) for the different question of proving correctness of a named polynomial-time function. No priority for the general idea of using cuts is claimed.

## Z78a · Exact exponents and conservation

Let T be the Z32a PV₁ base, U, or the indicated bounded induction extensions in their original language. Let Γ be any collection of sentences ∃u ∀v β(u,v), with β bounded in that language and either block possibly empty. Write

    E = ∀x ∃w (|w|>x).
    Pow(t) = ∀x ∃c (|c|=(|x|+2)^t),   t≥1.

Use the PI-95 capped identity. In particular Pow(t) says that the exact clock exists for every represented length. Let Full(e,k) assert success through a supplied full clock on every good pair for this one table and binary exponent, so ¬L* is ∃e,k≥1 Full(e,k), with k≥1 and table codes interpreted as in PI-95.

**Claim.** For every T+Γ model M with Full(e,k) there are M ≼ W and M ⊆ H ⊆ W with H an initial cut of W, H satisfying T+Γ, Full(e,k) and ¬E. For every positive t in H,

    H ⊨ Pow(t)    iff    t ≤ (k+2)^j for some standard j≥0.

Consequently T+Γ+¬L*+¬E is conservative over T+Γ+¬L* for every ∀x ∃y α(x,y) with bounded matrix. In particular

    T+Γ ⊢ L*    iff    T+Γ+¬E ⊢ L*.

A falsifier is a specified starting model without such a cut, or a proof on the stronger side without a weaker proof.

**Clock arithmetic.** Put r=k+2. In M, Full(e,k) implies Pow(k) by taking a longer explicitly positive tautology for each x, then clipping its clock to the required length. This is exactly the PI-95 argument. One can form a represented length b^k for any represented b≥2. Two ordinary products then give b^r. On supplied buffers the identities for power composition and monotonicity hold by [X74c](../X/cycle74.md), using saturation and synchronization of binary scans. In particular for positive b≥2, b^(s+1) exceeds b^s whenever the latter fits, in the sense of the cap at b^s plus one. No global totality of arithmetic exponentiation is invoked.

**Cut.** In an elementary extension W take a represented nonstandard length N greater than every **old bit length**, with N≥2^r. Finite satisfiability follows by concatenation, since 2^k is a represented length already and r=k+2. Impose the old-element inequalities and every standard lower bound by compactness. The original parameters e,k stay fixed. Put N₀=N and N_(j+1)=N_j^r externally for standard j. Each N_j is a represented length in W and the notation N_j=N^(r^j) is justified on the represented buffers by power composition. Form

    H = {z in W : |z| ≤ N_j for some standard j}.

This initial segment is closed under every fixed PV operation, since a fixed number of further stages absorbs polynomial bit growth by r≥3. It contains M, agrees with W on all bounded formulas by induction on syntax and inherits the universal base. Every indicated bounded induction instance holds by the interval form, checked with endpoints and all parameters in H. For U use the same argument on marked string lengths. Γ survives by retaining the witnesses from M and restricting the universal variables. The same preservation works for any further ∃∀ bounded-matrix sentence true in M.

For t≤r^j and |x|≤N_i, the clock on |x| fits below N_(i+1+j), since |x|+2≤N_(i+1). Truncating gives that clock inside H. For t greater than every r^j, apply Pow(t) to a word of length N. Its clock must exceed every N_j by strict base-two-or-larger powering on each supplied cap. No such word is represented. This proves the exact spectrum. Every good pair retained by H is good in W. Its full success there has clock length bounded by one more fixed number of stages, so that same clock is in H. Thus Full(e,k) survives.

Finally take D of bit length N in H. Its value exceeds every N_j. To see this without assuming total powers, let l=|N|. From N≥2^r get r≤l. Then N_j≤2^(l r^j)≤2^(l^(j+1)). For each fixed standard j, l^(j+1)<N−1 for nonstandard l. The last inequality follows from ordinary PV length domination of fixed powers, or by the elementary lower bound 2^(l−1)≥binom(l−1,j+2) for sufficiently large l, verified by induction through l on the fixed-degree Pascal recurrence. All shifts through N have a supplied N-bit word. Thus D≥2^(N−1)>N_j, proving ¬E. A counterexample to any claimed conserved conclusion has ∃∀ bounded-matrix form, so the construction preserves it. Completeness gives conservation and the positive L* equivalence by taking a contradiction as conclusion.

## Z78b · The fixed-assertion boundary

Say a structure has polynomial height if it has a represented nonstandard length N such that every element has bit length ≤N^d for some standard d depending on that element. These are external conditions. Keep T,Γ as above. Then

    T+Γ proves L_d for every fixed standard d≥1
      iff every polynomial-height T+Γ model satisfies L*.

For any one fixed d, T+Γ proves L_d iff all polynomial-height T+Γ models satisfy L_d. This includes d=2 without altering the deadline. Negation would require a discrepancy in either comparison.

In a polynomial-height model no nonstandard positive t can have Pow(t), by testing a word of length N. Thus every full solver there has a standard exponent, although its program need not be standard. For each standard d the exact buffers are PV terms and the fixed test equals the restriction of L* to d. These observations give the forward directions. Conversely a model refuting some L_d has Full(e,d) for its particular e. Apply Z78a with k=d. Now r is standard, so N_j=N^(r^j) gives polynomial height. The same e refutes both L_d and L*. All common premises in the stated class are retained.

**Consequence.** If all standard L_d are provable but L* is unprovable, then a full countermodel can still satisfy ¬E. Its witness k must be nonstandard, and the cut can be arranged with the exact exponent spectrum in Z78a. Such a model cannot have polynomial height. In particular another proof of the unary replay construction cannot by itself settle this gap. The argument does not identify any one L₂ proof with proofs at all exponents.

## Z78c · What can happen in standard ultrapower cuts

Fix a standard d and write PB_d for existence of a standard polynomial upper bound in raw table length on the shortest good pair missed by deadline (n+2)^d. Fix any nonprincipal ultrafilter on the positive integers. Form length cuts C_N inside the ultrapower of the standard PV structure by retaining all elements of bit length ≤N^a for some standard a, for arbitrary unbounded scales N=[N_i] with N_i→∞. Then

    PB_d iff all C_N satisfy L_d,
    PB_d for every standard d iff all C_N satisfy L*.

The quantified cuts are full initial length segments. A singly generated substructure need not contain the witnesses. Negation of either comparison requires an opposite outcome for the corresponding arithmetic and semantic conditions.

Each C_N inherits all true universal closures of bounded formulas and bounded induction by absoluteness. PB_d, with a fixed polynomial pair cap, has such a formulation using a smash majorant and explicit length test. Therefore it descends. Conversely, if PB_d fails choose for every i a valid table e_i missing no good pair through raw pair length (|e_i|+2)^i. These table lengths can be taken tending to infinity. A perfect table can be padded by adding unreachable states and remapping halts. In its absence finite exceptions can be absorbed by increasing the exponent. Take N_i=|e_i|+2 with lengths here in raw bits. The class e is in C_N. Every good pair in C_N has a fixed standard power bound in N and hence cannot be missed by e. Columnwise verification of the bounded success test, then absoluteness, prove ¬L_d there. The second equivalence follows by polynomial height. For d=2, [PI-81](../../proofs/ascent57.md) identifies PB₂ with nonuniform polynomial advice refutation. It does not identify it with a PV₁ proof.

## Cost and next review

No interpreter, selector or new advice is introduced. All internal computations start from actual clock strings or explicit fixed polynomial length bounds. The tower index j is always external and fixed for each use. The construction charges no native computation time beyond the original clock and does not give an algorithm for choosing arbitrary witnesses. Previous sources compared above concern other premises or weaker clocks. No literature priority or new independence conclusion is claimed.

Run python3 -B verify.py --lean from atg for the common checks. The following Python 3 arithmetic check prints Z78 176.

```python
checks=0
for N in range(2,13):
    for k in range(1,5):
        r=k+2
        cap=N
        for j in range(4):
            assert cap==N**(r**j)
            assert N**(r**j+1)>cap
            assert (cap+2)**k<=cap**(r*r)
            cap=cap**r
            checks+=1
print("Z78",checks)
```

Next test whether a witness of nonstandard full success can be forced down to a standard exponent by any sound extra bounded principles. A necessary obstacle for a direct transfer is the possible absence of polynomial height even after failure of length totality. The countermodel construction leaves P ≠ NP ⇒ NoRef₂ and P ≠ NP ⇒ PV₁ ⊬ L₂ open.
