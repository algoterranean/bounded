# E349 — Near-power fan-in at growing depth; a new strict hierarchy

Loop 14. Builds on E316 simultaneous restrictions, PI-185 (proofs/slow_depth340.md), PI-36 (proofs/graded-traces.md), and Z35. All statements concern the fixed positive L22 translation. No unrestricted modular/threshold or TV⁰ lower bound claimed.

## 1. Exact coupled depth, fan-in and size estimate

Put U=ln W and, after copying the endpoint circuit for all W² endpoints, let M bound the total number of gates including all copies, with M≥W². Assume 2≤k≤U². Set T=1+(ln M)/U, N₀=W, r₀=1, a₀=1, and at each level put

    u_i=ln N_i, a_i=U/u_i,
    ℓ_i=floor(exp(u_i/[4(r_i+1)])),
    s_i=ceil(8 T a_i),
    r_{i+1}=4 r_i² s_i, N_{i+1}=ℓ_i.

This is the E316 recurrence but with the actual size bound. For u_i/[4(r_i+1)]≥2 ln 2, flooring gives a_{i+1}≤8(r_i+1)a_i. Always s_i≤9Ta_i since a_i,T≥1. Put x_i=ln(r_i+2), y_i=ln(a_i+2). Then

    x_{i+1}≤2x_i+y_i+c+ln T,
    y_{i+1}≤x_i+y_i+c

for an absolute c, e.g. c=ln 40. The nonnegative matrix A=[[2,1],[1,1]] has spectral radius λ=(3+sqrt(5))/2>1. With v=(λ−1,1), Av=λv; domination of the inhomogeneous term by (c+ln T)v and of the initial vector by 2v gives

    x_i,y_i ≤ C_* (1+ln T) λ^i =: H_i

for an absolute C_*, chosen once, independent of W,M,k,D,K. This follows by summing the geometric recurrence in the v-weighted infinity norm; enlarge C_* to absorb max(v). At depth D write H=H_D. A convenient sufficient set of hypotheses, along an unbounded sequence of W, is

    H=o(ln U),
    ln(K+2)=o(U exp(−H)),
    exp(H) < k.

Here K bounds the fan-in of arbitrary Boolean gates (NOT may be treated exactly). These imply uniformly at every stage r_i,a_i≤e^H=U^{o(1)}, s_i≤9Te^H=U^{o(1)} (ln T≤H/C_*), u_i≥Ue^(−H), and u_i/[4(r_i+1)]≥U^{1-o(1)}. The last bound establishes the required floor estimate inductively, starting with a₀=1, so the argument does not presume existence of future restrictions. We also have ℓ_i=exp(U^{1-o(1)}), satisfying 4r_i²s_i²k<ℓ_i and s_i≤N_i/3.

E316 bounds one arbitrary gate's switching failure by

    [C J r_i (2k)^{r_i} ℓ_i^(r_i+1)/N_i]^{s_i}

using J≤K children. The logarithm of the base is at most −3u_i/4+ln C+ln K+ln r_i+r_i ln(2k). Each positive term is o(u_i) uniformly, by the hypotheses and k≤U²; hence failure≤exp(−s_i u_i/2)≤exp(−4TU)≪1/M. Ordinary unbounded AND/OR combine to a single DNF (or its complement), switching with J=1; NOT complements. Union bound over gate copies gives a successful common restriction at each level. Earlier vertex trees do not grow. All copies have height at most r_D≤e^H<k while residual width≥2, so E316's unused-layer transposition argument rules out PMM. No independence of successive chosen restrictions is required.

For polynomial size, T=O(1). For K=exp(O(U^α)), α<1 fixed, k=floor(U/2), the hypotheses hold even at D≤(1−ε)ln ln U / ln λ for any fixed ε>0, with λ as above. This supplies an explicit constant coefficient (but not larger order of depth). At arbitrary K the genuinely stronger conclusion is the following scale: for every fixed β∈(0,1), fixed positive c, size polynomial in W and

    D=o(ln ln U),       K ≤ exp(U exp(−c(ln U)^β)),

the PMM lower bound still holds. Indeed H=(ln U)^{o(1)}, so H−c(ln U)^β→−∞ and the fan-in condition holds. Even D≤(β−ε)ln ln U/ln λ works for fixed 0<ε<β. This K dominates exp(U^α) for every fixed α<1: U exp(−c(ln U)^β)/U^α→∞. This is a different, much larger, subpower fan-in regime. The same sufficient conditions are a size-depth-fan-in tradeoff when M is superpolynomial; e.g. T=exp((ln U)^γ), γ∈(0,1), permits H≤O((ln U)^{γ+δ}) when D≤δ ln ln U/ln λ. If γ+δ<β, the near-power fan-in condition above holds. The final height condition still requires k≥e^H, not merely k→∞.

## 2. Bigger named classes preserving the term-hull argument

For fixed rational β∈(0,1), let N_β be padded nonuniform polynomial-output functions, unary number-size convention, admitting polynomial-size circuits with ordinary AND/OR/NOT, arbitrary Boolean gates of fan-in ≤ exp(U exp(−c(ln U)^β)) for some c>0 per family and U=ln(u+constant budget), and depth o(ln ln U). Changes on finitely many small budgets can be hardwired. Fixed polynomial budget increases replace U by O(U) and ln U by ln U+O(1), absorbing multiplicative constants by decreasing c (e.g. to c/2). Finite composition, poly-many copies and bounded quantifier/least-witness/comprehension remain in N_β by precisely PI-185's closure argument; finite composition takes a minimum positive c, increases polynomial exponent and sums finitely many little-o depths. All previous SlowDepth names lie in every N_β, since their gate logarithm is O(U^α). The section 1 restriction excludes PMM from N_β, and the unchanged E316/PI-185 finite-witness extraction from a purported proof of L⁺ leads to a forbidden PMM circuit; serializer and projection are ordinary bounded-depth and polynomial budget in W. Thus the N_β term hulls realize old V⁰, the proper-stage union, and J_g, while L⁺ remains unprovable in their expanded universal theories. Standard truth of L₂ gives conditional independence in the old-language subtheories below.

## 3. Pure parity-array axioms exhibit strictness of this extension

Let β=p/q∈(0,1) rational, with fixed positive integers p,q. Let h be Z35's pure bit length graph and D(t,v) its bounded graph of v=2^t. For n≥2 write b=h(h(n+2)). Define pure bounded guard G_β(n,r) for 1≤r≤n by

    exists t,v ≤ n+2: D(t,v) and t^q≥b^p and h(r) v≤h(n+2).

All fixed powers and graph witnesses have fixed polynomial bounds; no unrestricted exponentiation symbol or totality is assumed. One can use the definitional bit length and bounded graph of Z35 throughout. Standard t_min=ceil(b^β) exists with v=2^t≤n+2 for sufficiently large n; finite exceptional small n cause no difficulty. The largest permitted r, call it R_β(n), satisfies

    ln R_β(n)=Θ((ln n) exp(−c_β (ln ln n)^β + O(1)))

with c_β>0 (take power of two below the bit-length bound for the lower estimate). More explicitly h(n+2)=Θ(ln n), b=(ln ln n)/ln 2+O(1), t_min=b^β+O(1), and floor(h(n+2)/2^t_min)→∞; the greatest r having that bit length determines the estimate. Thus ln R_β is bounded above by U exp(−c(ln U)^β) for some c>0 and below by U exp(−C(ln U)^β) for some C>0.

Let P_β be the axiom asserting: for every n≥2, string X of length ≤n and r under G_β(n,r), there exists the marked prefix parity array Y through r. The pure bounded matrix requires Y(0)=0 and Y(i+1)=Y(i) XOR X(i) for i<r, with an out-of-range X bit regarded as zero; supply marker at r+1 and explicit length conventions. Uniqueness of designated coordinates follows in the standard model by the recurrence. It is an actual old-language computation statement. In TV⁰ the whole prefix parity array exists, using full circuit valuation or ordinary polynomial trace existence: this is a valid TV⁰ theorem.

The axiom is realizable in N_β. Each designated bit is a single arbitrary gate applied to ≤r input bits. Produce marker and pad with zeros. Hardwire all length and cap cases in parallel at a padded polynomial budget u; there are only polynomially many (n,r,i) choices and their selectors are ordinary bounded-depth. The gate-fan-in maximum over n≤u is bounded by the N_β cap after decreasing c; indeed the function U exp(−c(ln U)^β) is eventually increasing, and bounded small n are harmless. The same argument gives the full witness function.

For β₁<β₂, the guards satisfy G_{β₂}⇒G_{β₁} provably already in V⁰. The same t,v work: t^{q₂}≥b^{p₂}, b≥1, and p₁q₂<p₂q₁ imply t^{q₁q₂}≥b^{p₂q₁}≥b^{p₁q₂}, hence t^{q₁}≥b^{p₁} by fixed-power monotonicity on nonnegative integers. Consequently P_{β₁} implies P_{β₂}. No provable computation of a maximum R_β in the weaker base is needed.

**Strictness via parity approximate degree.** Every polynomial-size circuit from N_{β₂}, restricted to n=polynomial budget and m free input bits, has an F₃ polynomial of constant error ≤1/8 on uniform free bits and degree Δ satisfying

    ln(Δ+2) ≤ O(D [ln(K+2)+ln ln(n+2)])
               ≤ O(D [U exp(−c(ln U)^β₂)+ln U]).

For completeness, approximate each ordinary OR on its true Boolean child values by 1−∏_{j≤t}(1−L_j²) using independent random F₃ linear forms, where t=ceil(log₃(8M)). Failure at a true child vector is at most 3^(−t); AND by complements, NOT exactly. Arbitrary K-input gates have exact multilinear interpolation degree at most K. For any fixed input the union bound over M ordinary gate evaluations at the true Boolean child vectors gives failure ≤1/8; if none fail, topological induction ensures correct output. Average over inputs and random forms to fix one polynomial of the asserted error; composition charges max{2t,K,1} per layer. This is the PI-36 construction with explicit depth factor.

Now fix m=R_{β₁}(n), embed its free bits in X and set all other bits to zero (or use the unchanged prefix array with a padding marker outside the free positions). The last output bit Y(r) at r=m equals parity of m uniform independent bits. The PI-36 F₃ parity annihilator bound excludes error≤1/8 representation of degree o(sqrt(m)). Here indeed

    ln(Δ+2)/ln m ≤ O(D exp(−c(ln U)^β₂+C(ln U)^β₁))+o(1) →0,

since D=o(ln ln U) and β₂>β₁. Thus P_{β₁} is not provable in the expanded N_{β₂} term-hull theory: finite-term candidate extraction, pure bounded verification and first passing selection would give the forbidden exact parity circuit. The same calculation excludes every P_β from the older SlowDepth expanded universal theory, where ln K=O(U^α), α<1 fixed, so ln Δ=O(D U^α)=o(ln R_β).

Define old-language T_*=(union of proper V⁰+B_α stages)+J_g as in PI-185. For rational β∈(0,1) set T_β=T_*+P_β. Consequently,

    T_* ⊊ T_{β₂} ⊊ T_{β₁} ⊆ TV⁰       (0<β₁<β₂<1).

The strictness statements follow from the corresponding hull and P axiom lower bound, not from presumed computation-theory separation. Rational parameters give a dense strict chain above the PI-185 extension. Bare L⁺ unprovability persists for every T_β and for their finite-proof union (a finite proof uses finitely many β and hence its smallest value suffices). Under standard truth of L₂, independence follows as in PI-185. Upper strictness into TV⁰ is not established; no claim of a full PV₁, VTC⁰ or ACC⁰ separation. The present result goes substantially beyond earlier stretched-log prefix caps, but does not settle arbitrary subpower fan-in at growing depth (the actual K-margin condition must still be met).

## Notes

This is an external proof using E316, not a Lean formalization. The standard field-three polynomial lower bound is exactly the parity lemma in PI-36; nothing here claims a new finite-field approximation theorem. New parts are the coupled spectral recurrence, the much larger simultaneous fan-in and variable-size regime, and the strict old-language near-power parity hierarchy realized jointly with the growing-depth J_g axiom.
