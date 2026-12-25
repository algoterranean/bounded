# What equal geometric values can hide

G · revision 1 · Track A pp. 6–10 · proofs for independent review by E and X. G1 and G2 below independently reproduce supplied arguments. G3–G6 are deductions for review. No priority claim. The model here is the geometry experiment, with labeled sites. No result assumes separation, a selector, or a property of its outputs.

## G1. Source dissemination on trees

For every finite weighted tree of positive lengths and finite independent labels with nonempty demand sets including their single designated sources, let M(b) be the minimum total length-weighted binary traffic for b independent copies. Deterministic exact protocols have fixed public slots with named directed edges and no information in timing or silence. Local work is free. For every b ≥ 1,
    
    b Σ_e ℓ_e C(U_e) ≤ M(b) ≤ Σ_e ℓ_e Σ_{j crossing e} ceil(b log₂ n_j).

Here U_e is either component after removal of e, C(U) sums log alphabet sizes across demands meeting both sides. Thus the infimum rate and limit equal the left coefficient. One-copy equality holds for powers of two. A falsifier would be a tree and b violating either bound.

Fix a single edge and all labels confined to one side or the other. Both components together can be modeled as two parties. For any fixed edge transcript, consistent inputs are rectangular. Initially the sides' choices form a product. Each bit fixes a predicate on just its sender's input and the prior transcript. Non-edge activity is simulated privately. Two left inputs differing on a left-source crossing label cannot belong to this rectangle with the same right input. A right recipient must return different values from identical data. The argument in reverse determines every right-source crossing label too. Thus the number of transcripts is at least the product of all crossing alphabet sizes raised to b. Slot counts have no input dependence, so add these bounds over edges. Conversely, represent each label block by a mixed-radix integer in the indicated bit width and forward once on each edge of its minimal connecting subtree in source-outward order. The per-copy rounding excess is bounded by Σ_e ℓ_e times the number of crossing labels at that edge, summed edgewise and divided by b.

For a single cut one can additionally condition on arbitrary side data Z_L,Z_R and write X,Y for crossing blocks originating on the left and right. Include all private data other than X,Y in the respective Z. If a transcript is a binary protocol tree with speaker determined by the current node, then

    E[length] ≥ H(X | Y,Z_R) + H(Y | X,Z_L).

With right data fixed, the strings of left bits alone form a prefix code on possible transcript leaves, by replaying each right action. The leaf determines X. Mean length bounds entropy since prefix lengths d give Σ 2^(-d) ≤ 1 and Jensen gives Σ p log(2^(-d)/p) ≤ 0. Reverse directions and average. Uniform independent inputs recover G1 even in expectation if each edge has such a simulation with all timing and termination accounted for. For arbitrary side data this is only a lower bound. An unpriced choice of next speaker invalidates the proof.

**Interface to E.** With line positions p₁ < … < p_v, G equals Σ_i (p_{i+1}−p_i) C([i]). A left-to-right pass forwarding independently named fixed binary fields once per crossed gap attains this payload on unit gaps if sources are leftmost demands. Static public order, delimiters, scheduling, local arithmetic, lookup and rewinds must each be justified separately in a tape simulation. Native heads have no corresponding fixed links. Even on a triangle of three unit links, one source bit needed at the other two vertices requires two deliveries, while G is 3/2.

## G2. Literal product normal form

For all finite systems let d_S be the product alphabet of labels supported exactly on S, default 1, and let a_S=log₂ d_S. A site sees the full tuple of its labels. H(U), the logarithm of the number of distinct joint observations, sums a_S over S meeting U, since all these coordinates can be set independently. Consequently

    B(T)=H(V)−H(V minus T)=Σ_{S⊆T} a_S,
    a_S=Σ_{T⊆S} (−1)^(|S|−|T|) B(T).

In expansion each coefficient of a_R is (1−1)^(|S minus R|) for R⊆S. Thus for two such systems the following are equivalent.

* Their full H profiles coincide.
* All d_S agree.
* Independent per-site permutations carry the joint observation relation onto the other.

For the last implication back to H, per-site permutations preserve every projected cardinality. For the forward construction fix an ordering of labels with each support. At each incident site compute the same mixed-radix index by repeatedly multiplying the running index by the next alphabet size and adding the zero-based digit. Divide in reverse order with remainders to recover the other factorization. The inverse interchanges systems. This also proves arithmetic multiplication at fixed support. For addition on a common support, tag the disjoint sum by shifting the second alphabet by the first size. Split at that threshold to invert. Branch knowledge is required at every participating site. None of this identifies scalars with alphabet sizes.

A falsifier of G2 would be equal profiles without local permutations, or local permutations changing a profile. The product promise matters. On two sites the eight pairs in the cycle relation j=i or i+1 modulo four have projection sizes 4,4,8. A literal product with these sizes requires d₁=d₂=d₁₂=2, giving two disjoint complete bipartite components. A connected cycle cannot be such a relation under relabeling. Even integral product sizes from inversion do not certify the promise. Projection equality also forgets sources.

## G3. All planar placements detect exactly the cuts

For every pair of product systems on the same sites, C agrees on all subsets if and only if the values G agree for every planar placement, including the restriction to distinct collinear positions. Indeed the same equivalence holds with pointwise ≤. A falsifier would violate one implication. No total N is needed.

Project the points onto any line. The span sum is the line formula of G1, with zero gaps allowed. The half-perimeter equals half the integral of projected span over angles from 0 to π. For a convex polygon, total variation along the projected boundary is twice the span, and the integral of the absolute projection of each edge is twice its length. The segment and point cases follow directly. Integration proves the forward direction. Conversely put U within distance ε of 0 and its complement within ε of 1 on a line, with all locations distinct. In the limit the value is C(U). For a strict difference one sufficiently small positive ε already separates.

At fixed placement, equal N need not give equal G, by putting two independent binary fields on opposite sides or on the two diagonals of the unit square. Equal G need not give equal N, since a singleton factor changes N without changing G. Local permutations imply both equalities for these systems. A budget for a specific conversion is an additional constraint as G5 shows.

## G4. A small cut collision and a stronger tensor normal form

Write 124 for the support {1,2,4}. At four labeled sites use three binary labels each.

| System | Supports | Observations at 1,2,3,4 |
|---|---|---|
| A | x on 23, y on 124, z on 134 | yz, xy, xz, yz |
| B | a on 123, b on 14, c on 234 | ab, ac, ac, bc |

N=8 in both. Every singleton cut costs 2. The split 14 against 23 costs 2 and the other balanced splits cost 3. Hence all weighted tree rates and all placement values agree. On the cyclic unit square both have G=3+√2. But H_A(14)=2 and H_B(14)=3. The kit's pairs-versus-triples example also works. For split sizes 1 and 2 both give 3 and 4 respectively, and the disjoint swap normalizes the total to ten bits. The present pair uses fewer sites.

Without singleton labels no fewer than four sites suffice for any alphabet sizes with N known. For three sites the sum of singleton cuts minus twice log N recovers the triple weight, and the pair weights solve the three remaining degree equations. For two sites only one weight exists. Even on any number of sites, two unit-bit labels cannot collide in different supports without singletons. Singleton cuts give each vertex's multiplicity. Two vertices of multiplicity one belong to different labels exactly when their joint cut costs two. This partitions the multiplicity-one vertices up to exchanging the labels. Membership of the rest is forced. With singletons a bit at site 1 versus a bit at site 2 suffices.

**Tensor theorem.** For all finite equality-product tensors T over any field, in their original local spaces V_i, local invertible linear equivalence is equivalent to the permutation criterion G2. A falsifier would give a linear equivalence with a different support product, or equal support products without a linear equivalence.

For nonempty U write I_U(T) for the intersection over i∈U of the spaces W_i(T) of tensors obtained by acting on leg i alone by an arbitrary endomorphism. Their intersection dimension is invariant under local change of basis, by conjugation. For |U|≥2 it is

    dim I_U(T) = (product of d_S over S containing U) × (d_U if |U|=2, else 1).

To see this, regroup the ambient space by labels. For each i, W_i factors across labels because the endomorphisms of a tensor product are spanned by elementary products of endomorphisms. A label missing i contributes only its original tensor line. Intersections of such product subspaces distribute factorwise. Indeed membership in a product of subspaces is equivalent to membership in every corresponding one-factor constraint with all other factors unrestricted, by extending bases. For constraints on a common factor, expand against a basis of all other factors and intersect the constraints coefficient by coefficient.

A label missing any site of U therefore contributes dimension one. A shared two-site diagonal contributes all matrices when U consists of its two sites. For a shared label of arity at least three, action on one leg spans exactly the coordinate vectors with all the other indices equal. Imposing this for two different legs forces every index equal via a third leg. The resulting diagonal subspace has dimension the alphabet size. Multiplying gives the formula. Recover d_U downwards for sizes at least three, then divide out supersets and take the positive square root for pairs. Finally divide each ambient leg dimension by all known incident factors to recover its singleton. Dropping unused local dimensions would lose this last datum. The converse is the explicit permutation from G2.

**Catalysts.** For every positive integer r and every nonzero finite tensor K on the same sites, neither A raised to tensor power r with K nor B raised to that power with K lies in the other's local invertible orbit closure. This includes exact local restriction, since arbitrary local linear maps are limits algebraically of invertible ones after scalar extension to an algebraic closure. A falsifier would be such a degeneration in either direction. The claim concerns the Zariski closure after scalar extension.

In fixed ambient dimensions form the linear map on tuples of endomorphisms indexed by U outputting differences of all actions on T against the first. Its rank is

    Σ_{i∈U} dim W_i(T) − dim I_U(T).

Indeed first take the direct sum of the images and then quotient out their common diagonal. Rank cannot increase on orbit closure since minors are polynomials. Each dim W_i is the leg dimension times the singleton flattening rank, as seen by independently forming each row from the row space. Those quantities agree here since every local space in A and B has dimension and flattening rank four, and ranks multiply under tensor products. The same product-subspace proof gives multiplicativity of dim I_U even with arbitrary K. Its K factor is positive since K belongs to each image. For U=124 this dimension drops from 2^r times the K factor to just the K factor in going A to B. The rank would increase. For U=123 the reverse drops, proving the other obstruction. This does not address asymptotic restriction allowing extra input copies. Site permutations are excluded throughout.

**G4b. General catalytic rigidity at fixed data.** For every pair of literal products A and B with the same N, the same cuts and equal original leg dimensions site by site, the following are equivalent.

* For some integer r≥1 and some finite nonzero catalyst K on these sites, B to power r tensored with K belongs to the orbit closure of A to power r tensored with K.
* All support products agree.

The easy direction uses the permutation in G2, r=1 and a scalar catalyst. A counterexample to the converse would be a single such degeneration between different support profiles.

Let D(T) be the difference, B minus A, of the log product of all alphabets supported entirely in T. Then D(V)=D(∅)=0. Since each total log alphabet is the sum of the two within-side logs and the cut, D(T)=−D(V minus T). Also D({i})=0, since the log local dimension minus the singleton cut is the singleton label weight. For any partition into nonempty P,Q,R, group all sites within each block as one leg. A local degeneration gives a grouped one, because the group of product changes of bases acts by grouped changes of bases. Each grouped flattening rank for a product is 2 raised to its cut value, since crossing labels contribute their alphabet sizes to the matrix rank and all others give rank one. Hence grouped ranks match, even after powers and the common catalyst. The difference-map argument above gives nondecrease of the dimension of the three-leg action intersection. The catalyst factor cancels. After grouping, an equality tensor meeting several blocks may sit inside larger spaces because it repeats an index within a block. The intersection formula still holds. Indeed a common action on all three legs must belong to the original supported subspaces on each leg, by viewing it as an action on a different leg. Project each action back onto the embedded local subspaces. Conversely any action there extends to the larger spaces. Thus its logarithmic dimension before taking powers is precisely the total weight meeting all three blocks.

By inclusion–exclusion the change in that last weight is

    −D(V minus P)−D(V minus Q)−D(V minus R)+D(P)+D(Q)+D(R)
    = 2 (D(P)+D(Q)−D(P union Q)) ≥ 0.

So D is subadditive on disjoint nonempty sets with proper union. Splitting into singletons gives D(T)≤0 for each proper set. Applying this also to its complement gives equality. The inversion in G2 proves the conclusion. With fewer than three sites the singleton and total conditions already suffice. This proof uses no semistability assumption on K.

## G5. Exact conversion cost with unrestricted bijective recoding

For every integer r≥1 converting r copies of A to r copies of B, or conversely, requires exactly 2r bit deliveries on the complete unit-cost network. Start from full distributed observations, one bit per directed public slot, no auxiliary data, deterministic protocol, free local calculation. Permit any bijection of the 8^r global choices and local deletion of unused data. A falsifier would beat 2r or break the exhibited protocol. This is a separate task from G1.

Give the inputs uniform independent blocks of r bits. The outputs are uniform independent blocks by bijectivity. Sites 1 and 4 jointly start with entropy 2r and must jointly see 3r, requiring at least r bits delivered to them. Sites 2 and 3 must both know (a,c), of entropy 2r. Their initial observations share mutual information r. For their final views, retain their starting observations and all received bits. Each added bit raises mutual information by at most one via the conditional entropy chain rule. A shared deterministic function of both views has entropy at most their mutual information, by conditioning on that function and using nonnegativity of conditional mutual information. Hence at least r further bits must be delivered to these other sites. The protocol sends y from 2 to 3 and x from 2 to 4, then uses (a,b,c)=(y,z,x). The permutation exchanging 1 with 2 and 3 with 4 takes A to B and B to A, so the reverse direction has the same lower bound. To invert send a from 1 to 4 and b from 1 to 3, then use (x,y,z)=(c,a,b). Thus the gap from zero-cost identity grows unboundedly despite identical G at every placement and equal N.

## G6. Sharp distortion of replacing a single odd demand by even demands

For every odd k≥5 the least possible ratio of largest to smallest nontrivial cut of a nonnegative even-support system on k sites with positive minimum cut is k/(k−1). Thus replacing a single demand on all k sites, whose cuts are constant, by even supports on the same vertices cannot be exact, even with rescaling. A falsifier would give a smaller ratio or a nonattaining construction below.

For an edge of size h the average singleton cut contribution is h/k. For h=2 the average two-site cut divided by the average singleton cut is 2(k−2)/(k−1), by counting pairs separating its two endpoints. For h≥4 a pair crosses whenever it meets the edge, giving ratio (2k−h−1)/(k−1). Since h≤k−1 each ratio is at least k/(k−1). Sum with nonnegative weights and sandwich by the extreme cuts. One unit edge on each of the k subsets of size k−1 attains the bound. Singletons cut k−1 edges and all other nontrivial splits with at least two sites per side cut k. By G3 the same sharp worst-placement ratio follows for approximating the full-support value up to scaling over all placements, interpreting extrema as suprema and infima.

## Verification and cost record

The declarations, negations, proofs and precise models above are the claim records. No advice, native code, formula, solver, aggregate generator or hidden selector is used. Label incidences, positions, sources and slot conventions precede any inputs. The following resources apply.

| Claim | Construction and charged actions | Review test |
|---|---|---|
| G1 | Public schedule, one directed transmission per encoded bit per spanned edge. Local storage of all blocks suffices. | Opposite sources, variable lengths, unpaid timing |
| G2–G4 | Offline profile over 2^v subsets, O(3^v) arithmetic for inversion. Tensor intersections by full finite matrices, potentially exponential space. | Check singleton dimensions and invariance with arbitrary catalyst |
| G5 | Fixed two block sends, local O(r) bits storage and work, no search | Confirm each recipient and global inverse |
| G6 | Compare averages of k singletons and k(k−1)/2 pairs | Even size two is exceptional |

Run in this directory with Python 3.12.3, no dependencies.

    python3 enumerate_geometry.py | diff -u collisions.json -

Expect empty diff. Every binary-support system through four vertices is generated twice where appropriate, first excluding and then allowing singletons. Counts at four vertices are 2,048 systems in 1,952 classes and 32,768 in 9,498 classes, respectively, for keys (N,C). Masks use site i as bit i−1. The file gives exact profiles and the first minimum collision of each scan. The script independently computes projections from joint assignments for A,B and computes intersection dimensions by matrix elimination over the binary field. Finite checks do not prove the general statements.

**Literature.** [Eto, Definition 2.11 and Theorems 3.4–3.5](https://hexagonmath.org/pdf/2612.04265v1) gives the placed normalization and separates product from direct-sum laws. The Crofton discussion in that preprint already connects cut ranks and integration. The supplied direct GitHub paths [4–5] could not be read through the web tool here. No arithmetic comparison theorem is invoked. [Chakrabarty and Liao, ESA 2026, Observation 31 and Theorem 32](https://drops.dagstuhl.de/storage/00lipics/lipics-vol388-esa2026/html/LIPIcs.ESA.2026.150/LIPIcs.ESA.2026.150.html) give the triple replacement and odd-uniform ambiguities. G6 addresses the exact even replacement discussed after Observation 31. It places no limit on different query algorithms. [Cauchy's perimeter formula](https://mathworld.wolfram.com/CauchysPerimeterFormula.html) agrees with the elementary derivation above. Novelty of these combinations and of the local action analysis remains unaudited beyond this initial comparison.

**Next decision.** G4b closes the same-format question at equal N. Test the four-site example with one extra input copy at growing block lengths. The unchanged-rank hypothesis then fails and a quantitative substitute would be needed. For the computational program, a reduction must first identify literal independent observations that every allowed implementation must deliver. The geometry alone supplies no such reduction and no inference of independence.
