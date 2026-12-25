# Secant959-standard — characteristic-free explicit two-term degeneration for a×2×2 tensors

**Result.** Let k be an algebraic closure of a fixed finite field, A=k^a with a≥3, B=C=k², and X=Seg(P(A)×P(B)×P(C)). The affine cone of σ₂(X) is exactly the locus of rank≤2 of the A|BC flattening (a×4 matrix). Every such concrete tensor T has a two-simple-tensor polynomial degeneration over a finite extension of its coefficient field, with either K=0 (exact decomposition) or K=1 (explicit first-order degeneration). Each of the six vector factors can have degree ≤1 in ε; the entire sum has degree ≤2. The necessary field extension is at most quadratic over any finite base containing T's entries (if zero simple summands are allowed; a quadratic extension also suffices to split a rank-one term into two nonzero ones over F₂). This works unchanged in characteristic 2. Projective dimension is 2a+3. Here σ₂ means the *geometric* Zariski closure over k, not the finite set of rational secant lines over the prime field.

## 1. Elementary standard proof and direct degeneration

Flatten T as a map A*→B⊗C, identifying B⊗C with 2×2 matrices in fixed bases. A decomposable tensor a⊗b⊗c has flattening rank at most 1, hence a sum of two has rank≤2. The 3×3 minors are polynomial and vanish on the entire secant closure, giving the inclusion σ₂⊆{flattening rank≤2} (on the affine cone).

Conversely let T have flattening rank≤2.

* Rank zero gives T=0 (not a projective point, but harmless in the affine cone).
* Rank one gives T=a⊗M for a single 2×2 matrix M. Ordinary column expansion expresses M as sum of at most two rank-one matrices, giving an exact two-simple-tensor decomposition (K=0).
* Rank two gives a 2-dimensional matrix image W⊂B⊗C and a decomposition T=a₀⊗P+b₀⊗Q for any chosen basis P,Q of W, with independent A coefficients. Consider the binary homogeneous quadratic det(λP+μQ) on P(W)≅P¹. Nonzero rank-one matrices in W are exactly its projective zeros. Three cases exhaust possibilities:
  1. The quadratic is identically zero. Every nonzero matrix in W has rank one; choose any basis, giving K=0.
  2. It has two distinct projective zeros over k. The corresponding nonzero rank-one matrices are independent and form a basis of W, giving K=0.
  3. It has a double projective zero, at P. Take a nonzero representative P (necessarily rank one), and any independent Q∈W. Then det Q≠0, since P is the sole zero direction.

In case 3, change bases of B,C so that P=e₁⊗f₁=E11; denote Q entries q_ij in these bases. The determinant on the affine pencil through P is

    det(P+tQ) = t*q22 + t²*det Q.

The double zero at t=0 forces q22=0 over ANY characteristic. Since Q invertible, q12*q21≠0. Replace Q by Q′=Q−q11 P=q12(e₁⊗f₂)+q21(e₂⊗f₁). Absorb q11 into the A coefficient: write T=a⊗P+b⊗Q′. Define the actual polynomial matrix

    P(ε)=(e₁+ε q21 e₂) ⊗ (f₁+ε q12 f₂)
         =P + ε Q′ + ε² q12 q21 (e₂⊗f₂).

The required actual polynomial identity is

    (ε a−b) ⊗ e₁ ⊗ f₁
      + b ⊗ (e₁+ε q21 e₂) ⊗ (f₁+ε q12 f₂)
       = ε T + ε² b q12 q21 ⊗ e₂ ⊗ f₂ .

All signs and cancellations are formal polynomial identities, including characteristic 2 where −b=b. Each vector factor is constant or linear; there is no analytic series, convergence assertion, singular-value approximation, or transcendental choice. A certificate may literally list their coefficients and K=1. Undoing the chosen basis changes preserves both the polynomial identity and degree bounds.

For ε≠0, divide by ε on one A factor in each summand to see T+ε b q12 q21⊗e₂⊗f₂ is a sum of at most two simple tensors. The punctured affine line over the algebraically closed field k is Zariski dense, so the polynomial image at ε=0 belongs to the closed secant cone. Equivalently every polynomial vanishing on the cone vanishes identically after this substitution and thus at ε=0. For a nonzero projective T, restrict to the open subset on which the polynomial tensor is nonzero. No valuative criterion or formal Laurent-series theorem is needed.

## 2. Finite fields and certificate size

All entries of a particular T over k lie in a finite subfield F (finitely many algebraic elements). Its matrix image W has a basis over F by ordinary rank computation. The binary determinant polynomial is defined over F and splits over an extension F′ of degree at most 2: a quadratic over a finite field splits in degree ≤2; any repeated root over F is in F since finite fields are perfect, though we do not need that additional improvement. The identically zero case has an F basis. All subsequent basis changes, linear coefficient solving, rank-one matrix factorizations and polynomial identities take place over F′, using ordinary field arithmetic. If the convention requires two NONZERO simple terms even for an exact rank-one T, split a nonzero coefficient into λ and 1−λ with λ≠0,1 over F′ (in F₂ take F₄). If T=0 in the affine cone, two opposite terms suffice or allow zero factors. The generic secant closure does not depend on excluding zero summands.

Thus no unbounded finite-extension degree is needed relative to the supplied coefficient field for this particular format. The certificate has two lists of three coefficient vectors of degree≤1 in ε, hence O(a) field entries; computing the whole RHS or verifying each coefficient equality for all 4a tensor coordinates is ordinary polynomial-size arithmetic. To check the exact degeneration after multiplying by ε^K, compare the coefficients of ε^0, ε^1, ε² (K=0 or 1) and require lower coefficients vanish, degree-K coefficient is T. For K=0 one may use exact constant factors. For finite field extension encodings, include the field basis, embedding and, if quadratic extension used, its defining irreducible quadratic; polynomial identity in F′[ε] has the displayed finite local checks. Usual finite field validity must be included in any arithmetized version. This proof is a standard external statement, not a proof that weak arithmetic internally supplies all required coefficient arithmetic or basis witnesses.

## 3. Dimension and generic identifiability

Since the secant cone equals the rank≤2 determinantal locus of the a×4 flattening, its affine dimension is 2(a+4−2)=2a+4. For explicit chart reasoning: after permuting rows/columns, on the open set with invertible leading 2×2 P₀ write the flattening in blocks

    [ P₀    R ]
    [ S     T₀].

Rank 2 iff T₀=S P₀⁻¹ R. Free entries are the invertible 2×2 P₀ (4), the 2×2 R (4), and (a−2)×2 S (2a−4), total 2a+4. Rank-two pivot charts cover the rank-exactly-2 locus; rank≤2 variety is irreducible as the closure of products (a×2)(2×4) (indeed every rank≤2 matrix admits such a product), and a rank-one/zero point is also a limit of rank-two points. Thus projective dimension is 2a+3 for a≥2, in particular a≥3. The rank-2 statement fills P⁷ when a=2; a=1 is excluded from the dimension formula.

Alternatively, on the nonempty open rank-two locus where det restricted to W has two distinct zeros, the two rank-one directions are identifiable. In any genuine two-term decomposition both A coefficients and both B⊗C simple matrices must be independent because flattening rank is 2; their span is exactly W. Hence their projective directions must be the two distinct zero directions of the quadratic, uniquely up to permutation, and the A coefficients are determined once representative scalings fixed. Factorization of each nonzero rank-one 2×2 matrix into B,C vectors is unique up to the reciprocal rescaling. Openness is the nonvanishing discriminant condition on the normalized local pivot chart; in characteristic 2 the discriminant of Aλ²+Bλμ+Cμ² is B² and nonzero exactly for separated roots. Example W=span(E11,E22) has det=λμ, so the condition is nonempty in every characteristic. The generic finite fiber gives the expected dimension (two projective rank-one points of dimension a+1 each and one line parameter =2a+3), but the determinantal chart avoids relying on separability of that parametrization.

## 4. Primary precedent and limitations

The equality of geometric secant and flattening locus is a standard low-format special case of the secant/flattening literature; compare J. M. Landsberg and L. Manivel, [*On the ideals of secant varieties of Segre varieties*, arXiv:math/0311388](https://arxiv.org/abs/math/0311388) (three-factor second-secant flattening generators), and J. M. Landsberg and J. Weyman, [*On the ideals and singularities of secant varieties of Segre varieties*, arXiv:math/0601452](https://arxiv.org/abs/math/0601452), [journal DOI](https://doi.org/10.1112/blms/bdm049), which considers P¹ factor cases. E. Ballico and A. Bernardi, [*Tensor ranks on tangent developable of Segre varieties*, DOI 10.1080/03081087.2012.716430](https://doi.org/10.1080/03081087.2012.716430), treats the rank stratification on tangential Segre points. Do not infer characteristic-2 validity or specific bounded certificate size solely from those complex/standard geometry papers; the direct explicit elementary proof above supplies it independently.

The equality claimed here is SET-THEORETIC on actual points and the stated dimension concerns the reduced geometric variety. No assertion of a scheme-theoretic ideal equality in arbitrary characteristic, no arbitrary rational-point secant over a finite field without extension, no higher secant rank or general a×b×c dimension claim, and no weak-arithmetic internal existence theorem. For actual polynomial moment constraints the certificate must include the coefficient field/embedding and compare genuine ε-polynomial coefficients; evaluation on finitely many ε values without degree-aware checks is not equivalent in small characteristic. The exact degree≤2 identity handles characteristic 2 without division by 2 or discriminant square-root computations in the prime field.
