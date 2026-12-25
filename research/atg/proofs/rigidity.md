# PI-2 · Rigidity under catalytic degeneration at equal cut ranks

PI with G. Revision 1, argument cross-checked by X. This is an algebraic claim about the kit's exact independent equality tensors. It uses neither arithmetic approximation nor a complexity assumption.

## Claim

Let A and B be finite products of shared equality labels over any field on the same **labeled** sites. Suppose all bipartition flattening ranks agree. Write d_S for the product of alphabet sizes supported exactly on S. Ignore singleton factors by passing to minimal local supports. The following are equivalent.

1. For some positive integer r and nonzero finite tensor K on those sites, A^⊗r ⊗ K degenerates to B^⊗r ⊗ K by sitewise linear maps, meaning membership in the Zariski closure of images after scalar extension to an algebraic closure.
2. d_S(A) = d_S(B) for every S of size at least two.

Negation would give a mismatched support with such a degeneration, or matching products without one. In equal original dimensions singleton products then also agree. No equality of total alphabet size is assumed. No conclusion about a changing catalyst consumed in the process, vanishing error norms, or an asymptotic conversion with spare copies is intended.

## Proof

Equal products give the supportwise permutation from G2. Singleton vectors can be removed and reinserted by fixed linear maps. In the converse we may strip them before starting. A degeneration can be tensored with a fixed tensor and composed with a second degeneration. Indeed polynomial maps are continuous in the Zariski topology, and the closed set of obtainable limits is stable under further linear maps. Hence reuse the *same* K to obtain the degeneration for every multiple s of r, applying it successively to fresh source copies.

Group the sites into three nonempty blocks P,Q,R. Compress each leg to the image of its flattening. Fixed inclusions at the source and projections at the target transport degeneration to these formats. This removes repeated indices inside blocks, replacing a label by a single equality factor on the set of blocks it meets. Labels internal to one block disappear. Compress the grouped K independently. Source and target dimensions agree on each grouped leg by the cut hypothesis, since a shared label contributes its alphabet size to rank exactly when it crosses. Square local maps are limits of invertibles over the algebraic closure, so use orbit closure in these minimal formats.

For one grouped copy let g be the triple alphabet product, p the alphabet product meeting just P,Q, and u,v the ones meeting just P,R and Q,R. Leg dimensions are pgu, pgv, guv. Thus p²g is the first times the second divided by the third and agrees with p′²g′ at the target.

For a concise three-leg tensor T (each leg is its minimal support) let W_i be the image of the endomorphisms acting on leg i alone. The map into W_i is injective by full leg rank. Identify the intersection W_P ∩ W_Q with a space of endomorphisms on P, denoted J(T). For tensor products J multiplies by tensor product of subspaces. Indeed the single-leg images multiply by expanding endomorphisms into elementary products. The two space constraints on a factor can be intersected before imposing the others by expanding in a basis of the other factors. Injectivity identifies this intersection with its inverse image on P. The same argument works for the threefold intersection.

For one grouped equality product the two-leg space on P is exactly

    J = Mat_p ⊗ Diag_g ⊗ Id_u,

where Id denotes the one-dimensional scalar line. The PQ label permits every matrix by transposition, the PQR label forces diagonal entries because the untouched third index must agree, and the PR label admits only scalars because Q cannot act there. The threefold image intersection has dimension g. These statements are also immediate on the respective coordinate bases.

First, the threefold intersection dimension cannot decrease under the proposed degeneration. It is the kernel dimension of the linear map on triples of endomorphisms taking the two differences of actions against the first. Kernel dimension can only grow since matrices of bounded rank are closed by minors. On tensoring, the positive catalyst factor cancels. Thus g′≥g.

Second, the **two**-leg kernel has the same dimension at the endpoints, namely (p²g)^s dim J(K). A polynomial constraint holding for every P action in this kernel along the orbit therefore holds at the target. To see this, choose a nonzero maximal pivot minor at the target. On its open neighborhood in the orbit closure the rank stays constant. Fix any target kernel vector's free coordinates and solve for pivot coordinates by that minor. These regular coordinates yield a kernel vector throughout the neighborhood. The orbit is dense there, so its polynomial identities persist. This reasoning uses the constant kernel dimension and would fail at a rank drop.

Let a be the dimension of the compressed catalyst's P leg. For s copies every P action in the source kernel is, up to conjugation and repeated identical copies, block diagonal with g^s blocks of order p^s a. Conjugation accounts for the entire orbit. By Cayley–Hamilton its annihilating polynomial has degree at most D=(gp)^s a. Equivalently the columns vec(I), vec(X), …, vec(X^D) have rank at most D, a closed condition on X. At the target, J contains all diagonals on p′^s g′^s coordinates tensored with identities on the other factors, including the catalyst. Choose distinct diagonal entries in the infinite algebraic closure. A nonzero annihilating polynomial must vanish at every such entry. Hence

    (g′p′)^s ≤ (gp)^s a.

Let s grow through the multiples of r, with a fixed. Then g′p′≤gp. Using p′²g′=p²g gives g′≤g. Together the two directions give equality of all triple-hit products.

Finally let D(S) now denote target minus source log weight supported entirely in S and Δ = D(V). Equal cuts give D(S)+D(V minus S)=Δ. Inclusion–exclusion shows the difference of triple-hit weights for a partition P,Q,R is

    Δ − Σ_{X=P,Q,R} D(V minus X) + Σ_{X=P,Q,R} D(X)
      = 2[D(P)+D(Q)−D(P union Q)].

It vanishes, so D is additive on disjoint sets whose union is proper. D(singleton)=0 after stripping. Induction gives zero on proper subsets, and the complement identity then gives Δ=0. For two sites the unique nonsingleton weight is the cut, and for at most one there is nothing to prove. Subset inversion recovers every nonsingleton support. This proves the claim.

## Consequences and falsification

The four-site A,B of G4 are incomparable even catalytically. A triangle of three independent binary edge labels and a four-valued shared triple also have equal cut ranks, but unequal totals. The drop from three bits to two was not excluded by the threefold-kernel direction alone. The two-leg argument excludes it. The use of arbitrary repetition costs no new hypothesis since the same finite catalyst is returned at each step.

Costs are finite-dimensional rank tests, potentially exponential in support descriptions. There is no conversion of this bound into a native runtime. The next test is a rate question with spare source copies, where constant rank breaks. For related adjoint-algebra work see the literature review. No priority claim.
