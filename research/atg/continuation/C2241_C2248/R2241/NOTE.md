# R2241 — Prime-local subspace Möbius factorization of the actual exterior independence flag

This extends G2236's real vector-transversal/exterior rank receipt, D2218's fixed common affine observation-space condition, ROOT2207/ROOT2215's exact modular witness-cover and L2206's canonicalization-invariant Val rank obstruction. The new algebraic width benefit is substantial: the integer disjointness matrix of all subspaces in an overlap of dimension j has full rational rank (and full rank at every *other* prime), yet at the defining prime p it has exact rank only 1+(p^j−1)/(p−1). At higher prime-power precision its exact nonzero-pivot width is given by dimensions d with binom(d,2)<s. This supplies a concrete source-rank architecture sufficient for a collapse contradiction **if an actual ordinary proof supplies the whole rank/Val chart with small overlap**, not a general proof that it does.

## 1. Actual independence of two private vector groups is a subspace-overlap relation

Fix a prime p and two fixed F_p-linear ambient subspaces U,V of a common finite vector space, with H=U∩V of dimension j. They must be common to the whole row/column class, not depend arbitrarily on a jointly evaluated raw key and witness. For an actual row F (and any row-private provided receipt data), suppose its actual local chosen vector list f(F) lies in U. For actual marked witness column w (and possible column-private receipt data) its actual chosen vector list g(w) lies in V. Let

    a(F)=span f(F) ∩ H,
    b(w)=span g(w) ∩ H,
    L(F)=[f(F) internally independent],
    R(w)=[g(w) internally independent].

The concatenated row/column independent-selection flag is exactly the integer 0/1 predicate

    Ind(F,w) = L(F) R(w) D(a(F),b(w)),
    D(A,B) = [A∩B={0}].

Necessity: each sublist of an independent list is independent; any common nonzero vector of their spans gives a dependence. Sufficiency: a dependence of the combined lists gives common vector, in H, from sums on both sides; if common vector zero internal independence forces every coefficient zero. Because span f⊆U and span g⊆V, their intersection is exactly a(F)∩b(w). Thus the mixed part of the actual exterior rank nonvanishing condition factors through the **actual overlap of fixed ambient linear spaces**, with local flags absorbed into row/column factors. This is not a count of raw labels or a statement that each individually chosen vector observes only j bits. Lean checks the exact binary coefficient-sum injectivity criterion under trivial intersection of local difference images; odd p vector-space criterion is mathematical as above.

Actual source interface: an A_C rank-check block of G2236 or a proved source-derived equivalent can use precisely this split vector layout. All local lists, their affine/nonlinear generators and actual rank check are genuine input data and literal gates. Given explicit side lists, local independence and intersection with fixed H are polynomial-time linear algebra in paid ambient coordinates. The factor width result itself needs only mathematical existence, not an algorithm producing the full matrix of local subspaces. If one instead has existential private record completions, summing rank flags can introduce modular aliases: the mod-p support conclusion requires actual 0/1 flag, a unique exact canonical section, or separately proved sound support/coset semantics. For arbitrary positive counts use paid precision above the count bound; the corresponding larger width in §3 must then be charged. No silently replacing count by nonzero indicator.

## 2. Sharp mod-p rank compression by counting common lines

The key elementary identity is

    D(A,B) ≡ 1 − Σ_{ℓ≤H, dim ℓ=1} [ℓ⊆A] [ℓ⊆B]    (mod p).

Indeed the intersection of dimension h has (p^h−1)/(p−1) lines: each nonzero vector belongs to its unique line and each line contains p−1 nonzero vectors. This integer number is 0 at h=0, and 1+p+…+p^(h−1)≡1 mod p for h≥1. Thus the complement is exactly 1 if trivial, else 0. There is no division by a nonunit at the defining prime; the geometric series is an integer count. Each term is an actual product of side-local indicators. Multiplying by internal rank flags L,R preserves factor width. Hence

    rank_Fp(Ind) ≤ 1 + (p^j−1)/(p−1).

For p fixed and j=O(log n), this is polynomial despite the number of possible subspaces in H being much larger (on the order of p^{j²/4} up to subexponential factors, see exact Gaussian coefficient count). This is a true prime-local geometry improvement over enumerating every intersection subspace as a separate label. It does not reduce the number of actual input bits or assume the ordinary source chart knows a short witness.

## 3. Exact prime-power profile and optimality on full subspace catalogue

Let 𝓛(H) be the full finite subspace lattice. Index by nondecreasing dimension, and write the integer incidence matrix

    Z_{A,S} = [S⊆A],     μ_d = (−1)^d p^{d(d−1)/2}.

Then exactly over integers

    D = Z diag( μ_dim(S) ) Z^T.

Here is the self-contained scalar identity needed: for an h-dimensional space, the number of d-subspaces is the Gaussian coefficient [h d]_p. Counting relative to a fixed hyperplane gives

    [h d]_p = [h−1 d]_p + p^{h−d}[h−1 d−1]_p.

The first term counts contained subspaces. For the second, intersect with hyperplane in a fixed (d−1)-subspace; each noncontained d-space is obtained by adjoining one vector with fixed nonzero transverse coordinate1, modulo choices differing by this intersection. There are p^{(h−1)−(d−1)}=p^{h−d} such classes. This recurrence proves by induction the polynomial identity

    ∏_{i=0}^{h−1}(1−p^i t)
      = Σ_d [h d]_p (−1)^d p^{d(d−1)/2} t^d.

At t=1 this is 1 for h=0 and 0 for h>0. Applied to A∩B it proves the displayed factorization (only S contained in both contributes). The integer sum involves actual coefficients, not cancellation mistaken for witness absence; its exact value is the defined Boolean rank flag. Lean verifies the signed product coefficient recurrence sum-at-one zero and the exact modular omission of coefficient terms divisible by precision; the general Gaussian subspace counting argument is mathematical.

Z is triangular with unit diagonal (strict inclusion lowers dimension), hence unimodular over integers and invertible modulo every prime power. Thus D has diagonal elementary divisibility factors μ_dim(S) under invertible integer row/column transformations. In particular:

* over Q and every field F_ℓ with ℓ≠p, D is invertible on the full subspace catalogue;
* over F_p rank is exactly number of dims0 or1 subspaces =1+#lines;
* over R_s=Z/p^s, the exact minimal inner dimension of any local two-factor matrix representation of full D is
      N(j,s)=Σ_{d≤j, d(d−1)/2<s} [j d]_p.

Upper bound: discard exactly terms whose μ is divisible by p^s. For lower bound use the diagonal form. If diag μ=A'B' with inner dimension t, image contains independent socle elements p^{s−1}e_S for every nonzero diagonal μ (multiply that unit-scaled p^a entry by p^{s−1−a}). The image of A' generated by t columns contains this image, and its socle as an F_p-space has dimension at most t: over the finite principal chain ring one can diagonalize an n×t generator matrix by selecting a nonzero entry of minimal p-adic valuation, scaling out its unit and clearing its row/column by multiples (all remaining entries divisible by the pivot), then repeat. Each nonzero diagonal cyclic ideal contributes exactly one socle basis element. Therefore t≥N(j,s). This lower bound is about exact full subspace catalogue; a restricted matrix/flag family may have lower width. It also explains the previously used actual-generator-column chain-ring property; no inverse of a nonunit invoked.

For fixed p,s the largest retained dimension satisfies d(d−1)/2<s; #d-subspaces≤p^{jd} by overcounting all ordered spanning d-tuples. Hence width remains polynomial when j=O(log n) and s fixed, with dependence on roughly sqrt(s) in exponent. Arbitrarily growing s can require superpolynomial width despite logarithmic j; one must pay that precision. Rank defect/signals are genuinely different across arithmetic places and precisions even though the actual Boolean matrix is the same integer 0/1 incidence. This is not a claim about arbitrary archimedean complexity invariant or general tensor rank.

## 4. Actual source charts, original mixed count and conditional PH argument

Suppose a fixed ordinary proof-source analysis actually supplies, on canonical residual raw F and bounded marked witnesses w as in L2206, an exact all-crossed chart

    Val(F,w) = Ind(F,w)

with the fixed split ambient spaces above (or finitely many common regimes with sound covered row/witness pairs). Here equality is **actual historical Val** (or valid-witness support via a verified actual projection), not arbitrary bare numerical rank assumption. Apply §2 field factorization; if j≤c log n eventually for a fixed prime p, rank of the literal matrix eventually polynomial. L2206's actual basis-witness-column advice then decides SAT in P/poly, contradicting PH noncollapse. In exact support variant use ROOT2207 at precision p. Polynomial many sound covered charts with separate side-local splits and small widths still allow union of polynomial witness-column advice, with L2214's polynomial number of true omitted positive keys recorded separately; an exponential list of mixed regimes or arbitrary hidden row/witness-dependent spaces is not free. Thus **common ambient intersection dimension** is a concrete geometric sufficient condition for an impossible ordinary-source certificate. Unlike D2218's affine observation intersection, subspace labels here themselves may range over exponentially many different spans; the exact defining-prime Möbius cancellation handles that large alphabet losslessly. D2218's caution still applies to varying spaces.

In the actual ROOT2215 universal parser/count gadget C=2+2Val, p=2, if actual t=Val is represented by this exact independence flag and source cut, then its mixed arithmetic count modulo4 has width ≤1+N(j,1): use one constant baseline matrix2 and twice the mod2 factorization of D with local flags. Lifting these 0/1 local factors to mod4 is legitimate because multiplication by2 kills any even error, **not** division by2 or a claim D mod4 has mod2 width. C∈2+{0} if false (i.e. 2), C≡0 if true; ROOT2215 actual coset cover gives polynomial witness advice under same chart. More generally multiplying a correct mod-p factorization of a rank flag by p^(s−1) preserves exact scaled residue at full p^s, if that coefficient is what the actual source arithmetic count truly uses.

This also distinguishes cancellation of actual **integer witness counts** from cancellation in an exact Boolean indicator decomposition: the incidence Möbius sum equals D as an integer 0/1 relation. No inference from a general contracted count being zero mod p. If actual accepted history counts are not canonical unique, one needs correct support/coset or enough precision as above. If only row-varying/column-varying unknown maps produce subspaces, a fixed H must contain all relevant overlaps or be otherwise verified; local per-input intersection small alone not enough to bound common matrix rank (D2218).

No proof currently establishes arbitrary ordinary PV proof generates these actual independent vector lists, fixed overlapping spaces, their small dimension, and complete/adequately covered Val relation. G2236's compact negative transversal receipt for explicit choices remains a separate structural class. Here the new result is a concrete local prime-rank upper bound and exact field/prime-power profile for such an exterior-rank source factorization, with meaningful consequence if derived, not independence or arbitrary low-rank SAT.

## 5. Verification

Nine Lean declarations, one axiom-free, no sorryAx: line recurrence, geometric identity and exact mod-p complement, signed q-coefficient product evaluation, omitted divisible terms, actual binary overlap span-sum injectivity under explicit additive group laws. General subspace Möbius count, exact prime-power minimal inner width and advice consequences mathematical as described, not imported external GLN.

Python enumerates actual small F_p subspace lattices, verifies exact integer incidence factorization and independent unimodular reduction to diagonal integer profile, defining and opposite-prime rank, and exact truncated precision formulas. For actual G2236 raw rank control a fixed literal Boolean incremental pivot circuit uses active flags (inactive row forced zero, rank flag ignores it); row/column input registers represent padded vector lists. It verifies all pairs of subspaces in H=F₂² and separately random actual lists in proper U,V of ambient F₂⁴ overlapping exactly H, with private independence checks. Historical raw Val equals expected global rank on these genuine witnesses, with one actual positive full old-Q packet. This direct actual fixed rank chart is not an arbitrary SAT parser or a run of hypothetical W; it tests an explicit small rank flag that has the required split semantics. No ordinary object-PV compiler claim. Local only, no push/commit.

Finite replay: 11 complete subspace lattices, 9,763 exact incidence-factor cells and 39,052 truncated prime-power cells (four precisions), full defining/opposite-prime rank tests and exact integer diagonal elimination. Example F₂⁴ has 67 subspaces but mod2 rank16, mod4/mod8 minimal width51, mod16 width66; other-prime rank67. Actual fixed rank-flag raw CNF 414 gates, 3,436,611 literal raw bits, 65 actual historical Val checks and one complete genuine positive Q packet.
