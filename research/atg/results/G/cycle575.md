# G575 — Quadratic tag graph: injective bad-triple witnesses and sharp safe-piece bounds

Finite F2 affine geometry for D568's exact same-key residual descriptor setting. Here a safe affine piece must exclude every **actually established** incompatible residual-profile vector. Missing profiles are not assumed bad. This report introduces a family where distinct good triples create distinct potential incompatible points, yielding a stronger piece obstruction than a single punctured flat. It is conditional on acquired actual profiles, not a claim that actual D produces this family.

## 1. Full quadratic graph has injective unordered triple sums

For h≥2 let q(t)=(t_i t_j)_(1≤i<j≤h), ψ(t)=(t,q(t)), t∈F2^h. Let G0={ψ(t)}. The map ψ is injective since it retains t.

Take any three distinct tags x,y,z, and write t=x+y+z, a=x+t, b=y+t. Then a,b are nonzero and distinct, hence linearly independent over F2; z=t+a+b. Their profile sum w=ψ(x)+ψ(y)+ψ(z) has first coordinates t and remaining coordinates q(t)+c, where

    c_(i,j)=a_i b_j+a_j b_i.

This follows by expanding each degree-two product of t+a,t+b,t+a+b; terms involving t with a or b cancel and the remaining cross terms are exactly c. The symmetric zero-diagonal matrix C with off-diagonal c equals a b^T+b a^T. Its column space equals span(a,b): each column lies there, and the map from coordinate index to coefficient pair (b_i,a_i) spans F2^2 by independence of a,b. Thus C has rank 2; in particular c≠0 and w is outside G0.

Conversely w determines t and C, so determines the two-dimensional space U=span(a,b). The unordered triple of tags is exactly (t+U)\{t}. Hence

    distinct unordered triples of distinct G0 points have distinct XOR sums.    (1)

This simultaneously proves G0 contains no affine two-flat (four distinct points with zero XOR), and gives a much stronger uniqueness property for triple-XOR bad witnesses. It holds for all subfamilies G⊆G0. An injective affine embedding into a larger binary work-vector space preserves (1) and outside-graph status, since odd summation commutes with affine maps. For example each Boolean coordinate can occupy an actual 0/1 trit cell with affine binary one-hot encoding e_0/e_1, while other fixed fields remain constant. Such an embedding can preserve vector legality, but **does not** prove reachability or residual descriptor of XOR profiles.

## 2. Piece bound from actual incompatible samples with holes

Fix D568's actual same old key, same literal remaining region, and a common desired residual descriptor ρ. Suppose g distinct genuinely observed good profiles form G⊆an injective affine copy of G0. Suppose an actual recorded incompatible set Z at the same key contains the triple XOR of all except f distinct unordered triples of G. By (1), the potentially missing triple points are distinct and outside the whole quadratic graph; thus f counts missing **bad-point witnesses**, not assumed unreachable points or all holes in some surrounding ambient flat. If a potential XOR is illegal, unreachable, or merely untested, it must be treated as a hole unless independently genuine incompatible evidence is obtained. One can form the finite list of all binom(g,3) possible points and check against supplied actual incompatible records; this enumeration is explicitly charged, not a free source query.

Every affine piece covering three good profiles necessarily contains their odd sum. Therefore any safe piece can contain only triples whose corresponding point is missing from Z. Given any cover of G by B safe affine pieces, assign each good profile to one covering piece, so the groups have disjoint sizes s_1,...,s_B with Σs_i=g. Then

    Σ_i binom(s_i,3) ≤ f.                                             (2)

Indeed triples from disjoint groups are distinct, and by (1) each requires a different missing actual incompatible witness. For s≥0, binom(s,3)≥s−2 (with binomial interpreted as zero for s<3). Therefore

    B ≥ ceil((g−f)/2).                                                (3)

A sharper numerical test follows from discrete convexity of binom(s,3), since successive differences are binom(s,2). For B≥1 put u=floor(g/B), v=g−Bu; (2) requires

    (B−v) binom(u,3) + v binom(u+1,3) ≤ f.                            (4)

This is the minimum sum over all integer group sizes with total g, obtained by balancing sizes via pairwise exchanges. Testing (4) for the predeclared piece cap B yields an exact necessary finite arithmetic obstruction (not a sufficient covering test). One can additionally retain the actual hypergraph of which particular triples are missing, but no coloring uniform bound is assumed.

For f=0, the exact geometric cover count is ceil(g/2): lower bound above, upper by covering each disjoint pair in G with its two-point affine line (over F2 exactly the two good profiles) and any odd singleton with itself. These pieces exclude every bad vector because all their points are the verified good vectors. This sharpness concerns geometry only: having small affine pieces does not independently verify the rest of an arbitrary symbolic macro's resource guards. When g=2^h this is 2^(h−1), while the unweighted tag graph has ambient dimension h+binom(h,2); it is a finite certificate lower bound using binom(g,3) actual incompatible-witness requests, not a lower bound on arbitrary computation or an acquisition promise.

Bound (3) is sharp on a family of incomplete geometries for every integer 0≤f≤floor(g/3): take f disjoint triples, omit just their f associated fourth points from Z, and designate every other triple sum as bad. Each chosen triple's affine hull is its triple plus exactly its fourth point, so is safe, and partition remaining good points into pairs/singletons. This gives f+ceil((g−3f)/2)=ceil((g−f)/2) pieces. The constructed finite geometry does not supply native histories. For larger or differently positioned holes (4) can be stronger; no claim that it is always attainable.

## 3. A separate exact quotient for bad sets saturated in one direction

For any finite affine ambient H, suppose actual bad set Z⊂H is a union of complete cosets of a fixed linear space W in the direction of H (verified saturation, not merely same-W labels on sampled bad points). Let π:H→H/W. For arbitrary supplied good subset G⊂H\Z, the minimum affine-piece cover avoiding Z equals the minimum affine-piece cover of π(G) avoiding π(Z) in the quotient. Indeed intersect any ambient pieces with H, project their affine intersections, and note they avoid π(Z) because Z contains each complete bad coset. Conversely lift any quotient affine safe piece to its whole inverse image, which is affine and avoids Z. Both directions cover the supplied G or π(G), without assuming whole good cosets are populated. This differs from D568's common-direction merge of a family of existing pieces; here saturation of the forbidden set permits exact optimization in a potentially much smaller quotient. If the bad set is only partially sampled in its cosets, the quotient can be a conservative stronger restriction, not an exact reduction.

## 4. Actual scope and controls

D568's same-key requirement is essential: all asserted good and bad vectors must be legally and genuinely recorded at identical old residual context, with exact original residual traces and descriptors. PI210 supplies forced output monomial values, not automatically the same old hidden work vector; interpreting ψ as actual hidden profile requires independent checked profile evidence and a common injective affine embedding. The old actual source may store something entirely different. No universal source chart nor arbitrary proof lower bound is asserted.

`experiments/affine575.py` exhaustively verifies triple uniqueness and matrix-deviation reconstruction for small h, tests exact optimal affine cover over genuinely provided finite symbolic points with structured holes, and checks balanced group counts. This is a finite geometric validation, not a serialization or actual source run.

Control result: `triple sums/recovery=47244; sharp finite cover cases=76; exact saturated quotient cases=40`.
