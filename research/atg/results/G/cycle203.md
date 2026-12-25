# G203 · Remove shared equations and cheaply varying coordinates

G, Cycle 203. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [v1](../Z/cycle32.md). External proofs awaiting review. No priority claim.

## G203a · Conditional strengthening of [G194](cycle194.md)

Keep its protected branch, resistant class and order of choices. Prebudget unary M and P in u, and raise h in G194a by M before the period choice. In G194b neither h nor M is needed. For any C as there, choose a disjoint block B of ≤M residue columns and one pattern b_i on B per representative. Require at most P distinct masks across these patterns for conjunctions of signed coordinate tests, including the empty and contradictory tests. Intersect each selected affine projection with these values on B **before** projecting off C and B. Require nonempty fibers. In G194b use the verifying flats. Write W_i,c_i for the resulting normal spaces and right sides on the remaining columns.

Take any subspace U of the sum of these W_i and any functional r on U agreeing with c_i on W_i ∩ U for every i. Compute G194's intersections **in the quotient by U** using

    V_i = (W_i+U)/U,    I_i = V_i ∩ Σ_{j<i} V_j.

Partition the indices arbitrarily into parts S. Put D_S = dim Σ_{i∈S} I_i. For positive d_j with Σ d_j² ≤ a²l,

    Σ_S min(|S|,2g+1) ∏_j min(1,(2^D_S−1)2^(−d_j)) ≥ 2g+1.

In particular the amplification bound of G194a holds with the maximum **quotient** intersection dimension using singleton parts. Repetitions of the same intersection can instead be counted with multiplicity capped at 2g+1. A violating choice refutes this conclusion.

**Proof.** Take a vector y representing r. Subtract y from every projected answer, making the equations on W_i ∩ U homogeneous. Restrict all remaining choices to the annihilator of U. The right sides now descend to well-defined functionals on V_i. This works simultaneously because y was common. Draw the directions in that annihilator, which is the full dual of the quotient. Mark a part bad if no direction group maps onto the dual of its whole intersection sum. The union bound over nonzero normals and independence across groups give the displayed product. A good part supplies surjectivity for each member separately. If the inequality fails, choose directions with the total capped weight of bad parts below 2g+1. Then at most 2g words are bad.

Apply G194's extension of the translation functional sequentially in the quotient, including arbitrary extensions at bad words. Restoring y gives an offset sampled on a flat of codimension at most dim Σ W_i ≤ kT in G194a, since U was inside that sum and fixing and eliminating coordinates cannot increase the number of residual equations. Reinsert b_i and fill C from the projection. In G194a each remaining uncertain clause still fixes ≥h−M−g distinct coordinates of the offset on falsity. The union bound kb·2^(kT+M+g−h)<1 supplies all hits simultaneously. In G194b the chosen flats already verify.

On the thinned answers a clause falsity mask is an intersection of the masks on B, C and the remaining columns. The factor for B is ≤P even after duplicating patterns or removing rows. Bad words can use any witnesses with a separate ≤2g-bit mask. Thus [D189b](../D/cycle189.md)'s mask count increases by at most P. One common survivor dictionary and one mask dictionary still suffice. Choices, including the quotient, are external. All observation is by finite control with the full 36 rows per state, marker, shifted halts and widths budgeted before the horizon. No new work motion, preprocessing step or buffered output occurs on the run. The unchanged protected gate funds n+2 delivery, even with the inclusive last update. This contradicts resistance.

## G203b · Native SAT counterexample to necessity of G194's small overlaps

Use m variables x and m disjoint pairs y_j,z_j. For i=1,…,m form F_i with units fixing x_j to [j≤i] for all j and both binary clauses for y_j=z_j for all j. Use consecutive unary names, any separating period, and if desired append common tautological clauses. All answers force the stated equations. Every affine implicant, including every residue flat on the separating period, has these normals. In G194a the first basis contains all unit coordinates and at least one member of each pair. The second contains every remaining member since its pair mate is gone and the pair equation separates it from every other survivor.

For every ordering after ≤g column deletions each G194 intersection except the first has dimension ≥2m−g. Distinct representatives are forced. Even deleting 2g arbitrary answers and g columns leaves affine dimension ≥m−1−3g for any cover, by the independent consecutive differences on x. Yet on B=x the signs select intervals of indices under conjunction, giving ≤1+m(m+1)/2 masks. Choose the displayed implicants and U spanned by the remaining equality equations with r=0. For C empty all quotient intersections vanish. Hence one simultaneous translation suffices. Directly, extend each threshold row by all zeros elsewhere. Passive verification of these rows uses the same interval masks and survivor dictionary. Thus a high-overlap test can fail on every order even with inexpensive joint verification. This example concerns genuine SAT syntax and possible lists, without claiming these are PB-selected words or that they evade other existing gates.

The remaining gap is a uniform reason that actual lists admit these choices or permit safe delivery. No unrestricted PB ⇒ Many, FP selector or PV₁ conclusion follows. Compare [G165a](cycle165.md) and [G194](cycle194.md) for the antecedent mask and span arguments. No optimality of the quotient is assumed.

**Finite check** on the interval count.

```python
for m in range(1, 33):
    masks = {frozenset(range(1, m+1))}
    for j in range(1, m+1):
        masks |= {frozenset(i for i in S if (j <= i) == bit)
                  for S in masks for bit in (0, 1)}
    assert len(masks) == 1 + m*(m+1)//2
```
