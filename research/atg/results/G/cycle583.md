# G583 — Sparse quadratic profiles preserve triple obstructions on separated tag codes

Pure finite F2 geometry combining G575's uniquely recoverable triple witnesses with G543's sparse pair libraries. The resulting lower bound still requires actually observed good and incompatible same-key hidden profiles as in D568; PI210's forced output features alone do not supply these.

## 1. Selected pair projection

Let selected pair graph E on h tag coordinates omit a graph H of maximum degree D. Define

    ψ_E(x)=(x,(x_i x_j)_{ij∈E}),  x∈F2^h.

Let T⊆F2^h be any finite set of tags of pairwise Hamming distance >2D. For three distinct x,y,z∈T, put t=x+y+z, a=x+t, b=y+t and U=span(a,b). The three nonzero vectors of U are exactly the three pairwise tag differences, so every nonzero vector in U has Hamming weight >2D.

As in G575, the triple XOR of selected profiles has first coordinates t and quadratic deviation given by the E-entries of the alternating matrix

    C=a b^T+b a^T,

whose column span is U. Every nonzero column lies in U. If all selected entries of C vanished, each column of C would have weight≤D (only omitted neighbors are allowed nonzeros). This is impossible since C has rank two. This part only needs tag distance >D. Hence the triple XOR is outside the **entire** sparse profile graph, not just the coded subset.

## 2. Distinct unordered triples have distinct sparse XORs

Suppose two triple XORs are equal. Their common first tag t is equal; let U,V be their two difference planes and C,C' the full alternating deviation matrices. Equality on selected coordinates implies M=C+C' has nonzero entries only on omitted pairs; each column of M has weight≤D. If U=V, the two triples are identical (they are exactly the other three tags of t+U), so suppose the planes differ.

* If U∩V has dimension one, choose its unique nonzero a, and write U=span(a,b), V=span(a,c). The alternating deviation matrix of a plane is independent of its basis over F2: basis change has determinant one, and wedge scales by determinant. Thus M=a(b+c)^T+(b+c)a^T. Here a and b+c are independent (otherwise U=V), so M has rank two, column span containing a. Any vector in its column space is a sum of at most two independent basis columns of M, each of weight≤D. Hence the nonzero a∈U has weight≤2D, contradiction.
* If U∩V=0, choose the four independent basis vectors a,b,c,d of U⊕V. M equals L J L^T, L=[a b c d], J block diagonal with two invertible alternating 2×2 blocks. Since L has full column rank, M has rank four and column span U⊕V. Select four independent columns of M as a basis. Relative to this basis U is a two-dimensional subspace of F2^4. Among its three nonzero coefficient vectors one has weight at most two: in each of four coordinates there are at most two ones across those three vectors (the third is the sum of the first two), so total weight is at most eight, not nine. Consequently U contains a nonzero sum of at most two chosen basis columns of M, of weight≤2D, contradiction.

These exhaust distinct two-planes. Thus every unordered triple XOR is unique, as in the full quadratic graph, despite the deleted pair coordinates. The argument does not claim distance >2D is necessary or optimal. When D=0 it recovers G575 without separation beyond distinct tags.

## 3. Deterministic separated sample extraction

Given ANY supplied finite subset S of distinct tags (e.g. those having independently verified good hidden profiles), greedily keep one tag and delete all others at distance≤2D from it, until none remain. Each deletion round removes at most

    V(h,D)=Σ_(j=0)^min(h,2D) binom(h,j)

tags. Thus the resulting code T has pairwise distance>2D and size g≥ceil(|S|/V(h,D)). The algorithm is explicit greedy, not maximum-code acquisition; pairwise distance comparisons are charged over the supplied sample. If using the full cube in advance, its 2^h tags must be charged. For fixed D, V is polynomial in h, so the full-cube construction leaves an exponentially large separated finite tag collection up to a polynomial divisor. For growing D or a tiny supplied sample the bound may be weak (even one), and no large family is guaranteed.

In particular G543's degree-b pair composition extremizers for fixed b have D=2b−2; they retain full degree≤2b output moment coverage and save h(b−1) pair gates while a separate chosen tag code of distance>4b−4 retains unique triple witnesses. This is a compatibility of two finite design properties, not an assertion that restricting to the code preserves the entire moment rank (that rank requires its own distinct sample/erasure guard). On all actual observed good tags, the greedy subset step is permitted without assuming every unobserved codeword is good.

## 4. Actual same-key conditional affine-piece obstruction

If actual genuine good hidden profiles on the selected separated tags are an injective affine copy of ψ_E(T), all unordered triple-XOR vectors are distinct and outside the full sparse profile graph. Suppose all but f of their binom(g,3) points have separately supplied actual globally legal incompatible records at the exact same old key and residual context as D568. Any safe affine piece contains an odd sum of any three of its contained good profiles, so assigning each of g profiles to one covering piece gives disjoint group sizes s_i and

    Σ_i binom(s_i,3) ≤ f,
    B ≥ ceil((g−f)/2).

The sharper balanced-size test and sharp geometric hole constructions from G575 apply unchanged (use pair lines or disjoint triple planes with untested fourth points). If f=0, exact geometric cover count is ceil(g/2). All points at which bad evidence has not been obtained, even known abstract profile vectors, remain holes. There is no inference that sparse forced output coordinates of actual e are its hidden work profile; the common injective affine embedding is a *separate checked hypothesis*. Neither D distribution, unobserved source paths nor universal compiler limits are assumed. Explicitly generating and matching triple sums costs up to binom(g,3) records; no source witness or clock step is free.

## 5. Finite controls

`experiments/sparse583.py` checks sparse wedge behavior and distinct XORs on separated codes with omitted matchings, cycles and sampled bounded-degree graphs, verifies greedy size bounds on supplied lists, and checks exact pair/triple-cover consequences on small separated samples. These are geometric controls only, not native-source execution.

Control result: `sparse code layouts=63; unique outside-graph triple sums=140787; greedy extraction checks=60; exact cover controls=60`.
