# ROOT1559 — Dense conditional replay charts and deterministic small-bias pruning

This strengthens ROOT1551's source-factory target and integrates A1558's nondeterministic wrong-pattern pruning (developed independently in this loop). It does not show that an arbitrary ordinary PV₁ proof supplies a chart.

## 1. Conditional chart rather than one guessed vector

Fix the same hypothetical ordinary finite E collapse P and actual Pass_P from ROOT1551. For a tuple of k arbitrary raw SAT keys X with genuine SAT-bit vector t(X), a polynomially checkable conditional chart certificate supplies an explicit polynomial-time predicate H_X on k-bit vectors and the actual implication

    H_X(t(X)) ==> exists e,u,zeta Pass_P(e,u,zeta).

It may use a uniform proof with the hypothetical positive input witnesses as variables and source-correct actual conditional negative transports as in ROOT1551. A genuine collapse forces t(X) outside every accepted chart. Neither actual membership of t in H nor the true bits need be known to the factory. A chart must be sound jointly, not inferred by independently checking a few sample masks. In particular a symbolic source witness choice may depend on t inside the conditional statement, but the resulting code, history and complete-pair coherent s must be actual simultaneously for that choice.

The chart can now permit *many* truth patterns, which reduces the strength of the extraction interface. For NP not subset P/poly, take k <= n^C, with n an external standard input length, and use the hard distribution/product hybrid exactly as in ROOT1551. With valid acceptance V and chart H, a polynomial size distinguishing test checks V and H(z). Under fair independent z its success probability is E[1_V dens(H)], where dens is uniform Boolean measure. Under actual SAT labels it is zero if P collapsed. Thus

    E[1_V dens(H)] <= k epsilon

on the ROOT1551 hard product, even when k is polynomial (not logarithmic). A randomized or partial factory producing charts of inverse-polynomial density with inverse-polynomial probability on every tuple contradicts collapse by choosing the error exponent larger than both exponents and C. A lone forbidden mask has exponentially small measure when k is polynomial, whereas a low-codimension affine chart does not. No assumption of an efficiently samplable hard distribution or new general independence claim.

## 2. Exact projection of a coherent affine source

Suppose independently checked actual symbolic replay from a source has the implication

    A m + C b = d ==> conditional Pass under t(X)=b,

over F₂ with auxiliary bits m (code/selection variables). Its genuine source certificate must hold for EVERY satisfying pair (m,b), with actual transports and histories, not just a linearization or equality of formal truth variables. The projected truth chart is {b : exists m, A m + C b = d}. If d is in im[A C], the projected chart is a nonempty affine subspace with codimension

    r = rank[A C] - rank A.

Proof: quotient the row target by im A, write Q for an explicit quotient matrix with ker Q = im A. Feasible b are exactly Q C b=Qd; rank(QC)=rank[A C]-rank A. Gaussian elimination provides uniform chart equations and an affine section m=m(b) on the chart. Its density is 2^-r. An inconsistent projected system has empty chart and cannot be used. The result accommodates any number k of free input truth bits. Compare G1554/Z1555's residual syndrome feasibility: fixing a nonlinear syndrome can produce this form (append syndrome equations); projecting the joint solution set gives the same rank formula. Strict ATA transfer might extract such a feasible chart, but nonzero residue by itself neither establishes rank nor uniform certification.

## 3. Small-bias hitting family: polynomial size for polynomial k, logarithmic r

A deterministic set H_(k,r) hitting every nonempty affine subspace of F₂^k of codimension at most r can be built in poly(k,2^r) time; this includes cosets NOT through zero. For k>=1 let q=2^s > max(1,(k-1)2^r); take finite field F_q and any nonzero F₂-linear functional ell:F_q -> F₂ (coefficient of 1 in polynomial basis works). Use all vectors

    h(a,b) = (ell(a), ell(ab), ..., ell(ab^(k-1))), a,b in F_q.

For nonzero t in F₂^k the parity t·h equals ell(a P_t(b)), with P_t nonzero degree at most k-1. For P_t(b) nonzero, as a ranges over F_q, multiplication is a bijection and ell gives exactly balanced bits. For roots it is always zero. Thus bias E[(-1)^(t·h)] = #roots(P_t)/q <= (k-1)/q < 2^-r. For a chart Mb=d of rank c<=r, discard redundant equations, and use Fourier expansion of the c equality indicators:

    Pr[Mh=d] = 2^-c sum_{y in F₂^c} (-1)^(y·d) E[(-1)^((M^T y)·h)]
              >= 2^-c (1 - (2^c-1)(k-1)/q) > 0.

Deduplicate the q² outputs; existence of a hit is retained. This family includes zero. Enumerate field construction (find irreducible binary polynomial by exhaustively trial-dividing by all monic candidates of degree ≤s/2); polynomial in q. Since q <= 2 max(2,(k-1)2^r+1), all costs poly(k,2^r); no unproved derandomization. This proof is elementary finite-field small bias, not a new small-bias construction in the literature.

## 4. Deterministic and nondeterministic SAT pruning from dense charts

The following conditions are intentionally *scale-stable*, since query sizes expand with the list width. Fix polynomially computable k(n)>=1 bounded polynomially in base n, r(n)<=C log(n+2) and a source checker running polynomial in n and query+certificate size. For every base n and every k(n)-tuple of legal raw CNF disjunctions arising in the following SAT decision algorithm on length-n inputs, require an accepted nonempty affine chart of codimension ≤r(n) whenever all queried formulas are UNSAT. For deterministic version, require an FP factory on all such tuples, with its output accepted on all-negative ones; malformed output or rejected certificate is allowed elsewhere. For nondeterministic version require merely existence of a polynomial-size accepted certificate on all-negative tuples. Soundness holds on every tuple, including SAT ones, independently of the coverage promise. No promise of positive-tuple factory success is needed.

In standard arithmetic suppose P really collapses, so all accepted chart predicates exclude true tuples. To decide SAT on F of length n, expand variables one by one, maintaining a list of residual formulas whose OR is equivalent to F. Let the distinct nonzero vectors of H_(k,r) be labels; S is their count. Whenever at least S nontrivial pending formulas exist, choose S, give them the labels, and query k raw marked disjunctions Q_j of exactly those whose label's j-th bit is 1 (empty OR is false). Query disjunctions use fresh variable copies or the standard raw compiler; truth is exactly OR. Evaluation of already constant residuals can immediately report SAT when true, delete when false. If S=0, H contains only zero, inconsistent with hitting every hyperplane when k>=1 and r>=1; handle r=0 separately: only full chart, immediate contradiction on any all-negative tuple with certificate, or trivial factory coverage fails. For general k>=1 choose q≥2 and the construction yields at least one nonzero (take b=0, ell(a)=1), so S>=1 even r=0.

If accepted chart contains 0, then actual query vector is nonzero, hence some selected formula is satisfiable: report SAT. Otherwise find a nonzero label inside the chart by explicit enumeration of H (it must exist). Remove the formula carrying that label: if it were the ONLY satisfiable selected formula, actual query vector would equal that forbidden label. Hence deletion preserves satisfiability of the entire list, even if unselected formulas exist. Repeat until list size <S. Expansion doubles bounded list; final fully assigned clauses evaluate directly. All maintained sizes, number of calls and disjunction encodings are polynomial in n. No true SAT bits or witnesses used to compute the label.

Deterministic factory: reject/malformed/missing cert branches report SAT. Soundness: on an original UNSAT input all residuals and disjunctions are UNSAT, so an accepted chart is always returned, cannot contain 0, and the algorithm reaches UNSAT. On SAT input deletion preserves satisfiability and a prematurely reported SAT is correct. Therefore P=NP under collapse. This uses bare P≠NP to exclude any such hypothetical P with this deterministic conditional-chart construction.

Nondeterministic version (A1558 generalization): guess polynomial-sized chart+certificate at each prune, reject invalid guesses; when chart contains zero or terminal list has a real SAT candidate, reject the UNSAT-certification branch. Accepted charts cannot remove the only satisfiable candidate, so no SAT input has a false UNSAT branch. For UNSAT input, all queries are UNSAT, coverage guarantees at least one accepted chart at each stage, and none contains zero; so a complete polynomially bounded branch certifies UNSAT. Thus UNSAT in NP and NP=coNP under collapse. Under NP≠coNP, only polynomial certificate existence (not deterministic extractor or inverse-poly density) is needed for all-negative structured tuples. Here dense affine charts enable polynomially many raw truth coordinates without exponential 2^k list blowup. For a single forbidden pattern and fixed k, A1558's original method is simpler.

The base scale n is fixed throughout pruning. For example, k(n)=n^a and r(n)=ceil(b log₂(n+2)) with fixed a,b and width at most O(k(n)^2 2^{2r(n)}) yields polynomial query lengths explicitly bounded by the source contract. A statement whose codimension guarantee is only O(log ACTUAL query length), with no uniform base-scale bound, need not meet this contract: width depends on codimension, query length depends on width. Do not silently treat these quantifiers as interchangeable. For a fixed proof with constant k,r this issue vanishes. No claims that off-the-shelf arbitrary PV proof terms have such a projection or uniform negative-tuple coverage.

## 5. Significance

We have reduced the direct target further: in an actual proof-specific conditional affine system, low rank of truth constraints after eliminating code/auxiliary variables is enough; neither a full explicit SAT vector nor exhaustive truth masks are needed. With an independently checkable chart certificate, deterministic source construction would suffice under P≠NP. Existence alone on a much smaller structured all-UNSAT domain would suffice under the widely believed NP≠coNP. This is distinct from assuming ordinary SAT efficient or an oracle ease premise. It gives a rigorous use for source-derived affine/power-residue techniques that extract a compact chart, but it is still an *additional unproved source property*, not an independence theorem under just the named hardness assumptions.

Lean checks conditional logical inference and one-candidate-deletion safety; Python exact finite field and matrix controls check construction, projected codimension, and SAT-pruning invariants. The finite distribution/hybrid, general Gaussian rank and ensemble Fourier proof are mathematical arguments, not fully formalized.
