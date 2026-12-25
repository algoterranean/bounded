# G511 · Exact signed-multiset compatibility rank at finite interface cuts

Cycle 511, G. Dependencies G495/G503 finite partial-algebra interface signatures and actual defining-equation restrictions. This is a finite mathematical tensor/matrix theorem applicable to supplied multiset record diagrams, not a general lower bound on sparse encodings, proofs, or all ground stages.

## 1. Signed multiplicity difference is the exact compatibility signature

Let A be a finite alphabet of K distinct record values. Consider the exact multiset equality relation between two lists, each of length m. Split the slots into two sides: the left side contains p slots of the first list and q slots of the second; the right contains m-p and m-q respectively. A complete assignment L to the left slots has signed count vector

    d_L(a) = count of a in its first-list slots − count of a in its second-list slots.

Define d_R similarly on the right. The full multiset equality holds if and only if

    d_L+d_R=0.

In particular repeated records require their integer multiplicities; comparing support sets alone is insufficient.

Take arbitrary supplied finite candidate lists of left and right assignments. Let D_L,D_R be their realized signed vectors and J=|D_L∩(-D_R)|. The Boolean compatibility matrix M has entry 1 exactly when the two vectors cancel. Grouping rows by d_L and columns by -d_R shows that M has one rectangular all-ones block for each common realized signature and zero on all other pairs. Consequently

    rank_F(M)=J over every field F.

Indeed a signature-indicator factorization gives rank at most J, while selecting one actual representative on each side for each common signature gives an identity J×J minor. This proof uses exact integer multiplicities in the labels; it is valid over any coefficient field because the resulting matrix entries are literally zero or one. Boolean rectangle rank and nonnegative real rank also equal J, since a nonzero rectangle cannot cross distinct signature blocks and one rectangle per common block suffices.

If further cross-side constraints are imposed, signed imbalance equality is still necessary but may no longer be sufficient. Independently checked compatible representatives for J' distinct signatures still produce an identity minor of rank J'. Other entries inside the blocks can be deleted, so exact rank=J cannot then be inferred without checking that all additional conditions factor locally or hold throughout the respective blocks. With weighted extension counts rather than Boolean compatibility, each nonempty disjoint block gives at least rank one over Q/R; exact rank can be larger, and counts may vanish modulo a field characteristic.

These statements concern the actual supplied finite assignments or their explicitly described unrestricted class. No realization of an abstractly possible signature in an unrelated diagram is implied.

## 2. Exact multiplicative fingerprints preserve feasible signed distinctions

For this paragraph take any nonzero positive factors f(a) such that products of factors are injective on multisets of the fixed full size m. This is only a conditional mathematical property of the supplied encoding, not an assertion about a random hash or a truncated register.

A left assignment's product ratio is

    rho_L = product(left first-list factors)/product(left second-list factors)
          = product over a of f(a)^d_L(a).

Thus equal signed vectors give equal ratios. Conversely, on feasible left signatures with a compatible opposite right assignment, different signed vectors cannot have the same ratio. Suppose d_L has a compatible right assignment R_0 and a second left assignment L' has rho_L'=rho_L. The full product match with R_0 also holds for L'. Both complete lists have size m, so the stipulated full-size injection implies exact multiset equality for L' together with R_0. Therefore d_L'=-d_R0=d_L.

This argument needs only the stipulated size-m injection, even if cross-products used to compare two partial ratios have more than m factors. It says nothing about collisions among infeasible partial signatures which have no accepting right counterpart. If an encoding's injection is proved only on some restricted complete domain, both compared completions must lie in that verified domain.

In this cut the product equality relation has the same compatibility matrix as above. A tensor factorization of this matrix through a bond space of dimension D must have D≥J by matrix rank; a deterministic left summary distinguishing every feasible signature likewise needs at least J distinguishable states. These bounds refer only to this specified finite relation and cut. They are not a lower bound for an arbitrary circuit, proof, graph decomposition, or tensor network with a different cut or with additional constraints.

## 3. Exact unrestricted common-signature count

Assume K≥1 and that record slots may independently take any values in A, without sorting, identity or other constraints. For a signed vector d put

    a = sum of positive components of d,
    b = sum of absolute values of negative components.

It occurs on the left precisely when a−b=p−q, a≤p and b≤q: place the unmatched positive and negative occurrences and add p−a=q−b common cancelling records. Its opposite occurs on the right precisely when b≤m−p and a≤m−q. Hence the common feasible ranges are

    a−b=p−q,
    0≤a≤min(p,m−q), 0≤b≤min(q,m−p).

For fixed a,b, choose u positive-coordinate labels and v negative-coordinate labels disjointly. Define Cplus(s,k) as binom(s−1,k−1) for s≥k≥1, one for s=k=0, and zero otherwise. It counts positive compositions of s into k parts. The exact number of distinct signed signatures of masses a,b is

    sum over u+v≤K of binom(K,u) binom(K−u,v) Cplus(a,u) Cplus(b,v).

Summing this over the displayed feasible a,b gives J exactly for the unrestricted equality relation. Each count vector has one disjoint signed support and multiplicity composition, counted once. Slot permutations give no new count vector.

In particular p=m,q=0 gives binom(K+m−1,m), the ordinary number of size-m multisets. In the balanced cut p=q=t with m≥2t and K≥2t, the term a=b=u=v=t alone gives J≥binom(K,t)binom(K−t,t). These are conditional combinatorial counts for the unrestricted slots. In any supplied finite diagram with typing, unique identities, ordering, defining-equation or other restrictions, its realized common signatures can be fewer; these unrestricted counts are not automatically lower bounds there.

## 4. Identity-bearing records and unlabeled equality partitions

For complete records carrying fixed occurrence identities, equality of full record multisets aligns each identity's data fields. If we now compare up to private-label renaming while retaining fixed named shared labels, the relevant signature is the equality partition of all aligned color-field occurrences, tagged by the actual shared label wherever a block meets one. Retain all noncolor payload values and record identities literally. Two such complete record multisets coincide after some private-label bijection fixing the shared labels if and only if these canonical signatures agree. Necessity follows from label equality being preserved; sufficiency matches corresponding private blocks bijectively, then extends over unused labels if a common finite palette is prescribed.

Therefore the orbit-matching compatibility tensor again has rank equal to the number of common actually realized signatures, now signatures of unlabeled equality partitions rather than numeric codes. If a common palette of K labels has b fixed shared labels and one signature uses k private blocks, there are exactly (K−b)_k possible injective private labelings when unrestricted labels are available. If both sides contain all these concrete labelings, literal equality has an identity of rank (K−b)_k within that orbit, while orbit equality has one signature block of rank one. When counting labeled solutions rather than quotient compatibility, the multiplicity weight must be retained. An integer fingerprint of literal numeric record values is not itself invariant under private renaming; a valid orbit reduction must genuinely canonicalize those labels or account for their symmetry.

In particular, if the only data are r distinctly identified private-return positions with no additional constraints, their private equality partitions are Bell(r) signatures, while their unrestricted numeric assignments over K labels are K^r. The equality-partition spectrum with precisely k private classes is the Stirling number S(r,k), with labeled multiplicity (K)_k. In a supplied constrained diagram, replace these possible counts by the actually realized common signatures. G495's finite private-result fragments and G503's actual constructor-dependent interface families illustrate why imposing genuine defining equations can reduce that realized orbit count: if many derived equalities are determined by a smaller base partition, they contribute no further independent signature choices. This paragraph uses that already established finite partition distinction, not any assertion that arbitrary ground stages have such a reduction.

## 5. Scope and controls

The theorem provides an exact finite signed-incidence rank and conditional counting formula, with an orbit comparison for supplied labeled records. It does not establish small or large width of a complete sparse encoding, arbitrary source compatibility, or satisfiability of any other stage. Additional constraints must be included in any actual candidate list or checked pair certificate before drawing its rank consequence.

The finite controls in experiments/fingerprint511.py enumerate small multiset relations at various cuts, compare direct compatibility matrix ranks with the signed-support formula, check feasible deterministic-product ratios, and compare literal labeled record rank with actual unlabeled equality-partition signatures.
