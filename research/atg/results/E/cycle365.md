# E365 — Size/depth tradeoff and an unbounded sequence of cap tiers

Loop16. Validates the CYCLE_364_HANDOFF candidate and extends it through all fixed iterated-log multipliers and even supplied log-star-height multipliers. References: E316 simultaneous switching; E349 exact spectral recurrence and parity approximation; E357 old-language union A_4; PI185 J_g; L348 supplied bit-length chain. This is an external circuit/term-hull theorem, not a proof of independence at the full stronger bounded-arithmetic endpoints.

## 1. A profile theorem with superpolynomial semantic circuit size

Write L_i(u) for iterated natural logs with harmless small-budget conventions. Consider a positive standard profile F(u) such that, as u→∞,

    L_5(u) = o(F(u)),       F(u)=o(L_2(u)),                         (1)

and with the following padded stability condition. For each fixed C≥1 and all sufficiently large u, uniformly over n≤u^C with ln(n+2)≥sqrt(ln u), there is a fixed d_C>0 such that F(n)≥d_C F(u). (All profiles below meet this condition; proof in §3.)

Define B_F as padded polynomial-output (string lengths and numerical magnitudes polynomial), nonuniform functions with fixed-depth circuits using ordinary unbounded AND/OR/unary NOT and arbitrary Boolean gates. Each family may have its own constants a,c>0 and size constant, with

    size ≤ exp(O(L_1(u) L_4(u)^a)),           ln K ≤ L_1(u) exp(−c F(u)).

Depth is a fixed constant per family; arbitrary truth tables are charged as single gates as in E316. The circuit description/number of gates need not have polynomial size; only outputs/number values have that budget. This distinction is essential.

**Padding and closure.** Any implementation at n≤u^C, including all hardwired length cases at those budgets, has log size O(L_1(u)L_4(u)^a): iterated logarithms are monotone and L_4(u^C)=L_4(u)+o(1). Its log fan-in is bounded by L_1(u)exp(−c'F(u)) for some c'>0. Indeed for the high range ln(n+2)≥sqrt(ln u) use the assumed d_C comparison and absorb the fixed C multiplier by decreasing c'; for the low range use ln K≤ln(n+2)+O(1)≤sqrt(ln u)+O(1), which is dominated by L_1(u)exp(−c'F(u))=(ln u)^{1-o(1)} by (1). Fixed small circuits are harmless.

Fixed finite composition preserves this resource bound, using polynomial intermediate **value/length** budgets, the maximum of finitely many size exponents a, a minimum positive c after padding, and the sum of finitely many constant depths. Polynomially many parallel copies and ordinary bounded selection preserve it, because adding O(ln u) to the log size is absorbed and adding O(1) layers keeps depth fixed. This is precisely the closure used in the E316/PI185 term hull: bounded number quantifiers enumerate polynomially bounded values, and named truth, least passing witness, and comprehension-array functions remain in B_F. All names have polynomial value/output bounds independently of their circuit sizes; standard padded declarations and true universal quantifier-free closures in an elementary extension yield the V⁰ term hull. Thus finite term covering of positive existential bounded matrices, checked first passing selection, and projection operate in B_F. The model-theoretic argument does not require polynomial-size circuit descriptions as additional witnesses or names. We do not claim a uniform computational algorithm for the names.

**PMM exclusion.** The E349 recurrence applies to such circuits (it explicitly allows superpolynomial size). Choose fixed-endpoint k=floor(ln W/2) on the full layered permutation promise and copy all W² outputs. Standard padded input budget and serializer/projection are polynomial in W, so the above closure gives M≤exp(O(U L_4(W)^a)), U=ln W, and ln K≤U exp(−c F(W)). Thus T=1+ln(M)/U=O(L_4(W)^a), log T=O(L_5(W)), and with fixed depth D the E349 spectral bound has H=C_*(1+ln T)λ^D=O(L_5(W)). Uniformly,

    H=o(ln U),       ln(K+2)/(U exp(−H))→0,       exp(H)=U^{o(1)}<k,

using the strict first condition of (1). All switching side conditions, floors, union bound over actual M gates, and the unused-layer contradiction are E349's exact ones. PMM is therefore excluded from B_F. The unchanged positive L22 full-trace finite-witness extraction and padded serialization would compute that PMM circuit from a proof of L⁺, so bare L⁺ is unprovable in the expanded B_F hull theory. Conditional independence under standard L₂ truth follows as before.

**J_g is in B_F for every such profile.** Expand each W×W prefix product of length j=1,…,k≤g(W)=O(L_4(W)) into a depth-two OR of all W^(j−1) path conjunctions (j=0 identity). Across all prefixes and all outputs this uses at most O(k W^(k+1)) AND/OR gates plus polynomial packing (input literals/wires are bounded by another polynomial factor). Its log size is O((k+1)ln(W+2))=O(L_1(u)L_4(u)) at padded budget u; selectors over polynomially many width/layer cases add only a fixed number of layers. Thus the exact PI185 J_g matrix has B_F witnesses using ordinary gates only, at size exponent a=1. This would not be a polynomial-size constant-depth implementation, and we do not claim one. Polynomial output still holds. The proper B_α interpreter witnesses likewise belong whenever their fan-in is smaller than the profile cap, which follows from (1) for every fixed stretched-log exponent.

## 2. General parity guard and strictness

Suppose F is given by a pure bounded guard whose standard threshold t_min(n) lies between positive constant multiples of F(n), and whose only extra condition is

    1≤r≤n, exists t,v≤n+2: D(t,v), t≥threshold as guarded,
    h(r)v≤h(n+2),

where D is Z35's bounded graph of v=2^t. All profiles below use fixed integer powers and pure bit-length graphs; the log-star profiles use a supplied chain. Since F=o(L_2), t_min≪ln n and D has standard witness v≤n+2 eventually. With floor(h(n+2)/2^t_min)→∞, the maximal standard r, denoted R_F(n) only metalevel, satisfies for suitably chosen constants 0<c_F≤C_F

    L_1(n) exp(−C_F F(n)) ≤ ln R_F(n) ≤ L_1(n) exp(−c_F F(n)).

Indeed h(n+2)=Θ(ln n), h(r)≤h(n+2)/2^t_min, and the largest integer with the permitted bit length has logarithm Θ(h(n+2)/2^t_min). Standard exceptional small n can be hardwired; nothing asserts R_F total in the weak base. Let P_F assert the E349 marked prefix parity array through r under this guard. It is pure old-language and a theorem of TV⁰. Each designated output uses one arbitrary parity gate of fan-in≤r, all packed outputs and input length/number selectors are polynomial in budget; §1's padding stability bounds the maximum of all such gate fan-ins at n≤u^C. Standard guard validity is pure bounded-number checking, which can be addressed in ordinary bounded-depth circuits at polynomial size. Thus B_F realizes P_F, including any supplied polynomial-size chain input and guarded default cases. B_F also realizes P_{F'} whenever F/F'→0 (the latter has the smaller cap), provided the respective guarded witness family has the explicit bounds above.

**Separation.** If F_small/F_large→0, an expanded B_{F_large} term hull cannot prove P_{F_small}. As E349, finite term cover and pure bounded verification plus checked choice obtain an exact circuit for the unique last parity bit at n, r=R_{F_small}(n), with all r bits free. Supplied chain inputs are hardwired standard valid chains, polynomial length. A marker outside the free bits can enforce length (use n+1 or a fixed final unused bit if necessary). All budgets remain polynomial in n.

For size bound M≤exp(O(U L_4(n)^a)), U=ln n, fixed depth D, the PI36/E349 field-three approximation has error at most 1/8 on uniform free bits and degree Δ satisfying

    ln(Δ+2) ≤ O(D[ln(K+2)+ln ln(M+2)])
            ≤ O(U exp(−c F_large(n)) + L_2(n)+L_5(n)).

Here per ordinary OR/AND use t=ceil(log_3(8M)) independent random linear forms as in E349, union bound at true child values, and exact multilinear polynomials for arbitrary K-input gates; fixed depth multiplies degrees. The larger size increases ln ln M only to O(L_2+aL_5), not to O(log M). Choosing a deterministic polynomial by averaging is valid at this M. Since ln R_{F_small}(n)≥U exp(−C F_small(n)), the cap term ratio goes to zero by F_large≫F_small, and the log-size term ratio tends to zero by F_small=o(L_2). Hence ln Δ=o(ln R), Δ=R^{o(1)}=o(sqrt R), contradicting PI36's F₃ parity annihilator bound. This is checked witness extraction, not an assumption that arbitrary proof witnesses compute parity.

The same argument excludes the unguarded full prefix parity axiom F_full from every such hull: m=n, so the displayed log-degree bound is o(U). F_full is provable in TV⁰ and is the usual parity-prefix axiom of V⁰(2) up to packing. This supplies strict inclusion in TV⁰ at every stage and finite-proof union covered below, without proving L⁺ nonproof inside TV⁰ or V⁰(2).

## 3. Explicit profiles, padding proof, and pure guards

Let b_j(n)=h^j(n+2). For fixed j, b_j(n)=L_j(n)/ln 2+O(1) at large n. For any fixed j≥3 and n with ln(n+2)≥sqrt(ln u), the following uniform lower bound holds: b_j(n)≥b_j(u)/2 eventually. Indeed b_2(n)≥(1/2)b_2(u)−O(1), applying h gives b_3(n)≥b_3(u)−O(1), and further fixed h iterations preserve a bounded additive difference or a bounded multiplicative comparison. This uses only standard integer asymptotics; no nonstandard partial logarithmic computations. For polynomial upper n≤u^C, all relevant b_j(n) also have eventual uniform upper bounds by constants times b_j(u). These estimates prove (1) and padding stability for the next two families.

**Fifth-log powers.** For each fixed rational p=a/b>1, F_p(n)=b_5(n)^p. The guard threshold is t^b≥b_5(n)^a. These obey (1) and the padded lower comparison. They are strictly above all E357 fourth-log powers in cap: b_4^γ≫F_p for γ>0, so B_{F_p} realizes A_4. This explicitly validates CYCLE_364_HANDOFF's candidate size/depth class. No exact equality of the new profile and L_5^p is required; constants absorb b_5~L_5/ln 2.

**Iterated-log multiplier profiles.** For integer j≥6 and rational δ=a/b>0 set

    F_{j,δ}(n)=b_5(n) b_j(n)^δ,        guard t^b≥b_5(n)^b b_j(n)^a.

This also obeys (1) and padded stability. It is smaller than every F_p with p>1: b_j^δ=o(b_5^(p−1)). And for fixed j and δ₁<δ₂, F_{j,δ₁}/F_{j,δ₂}→0, while F_{j+1,η}/F_{j,δ}→0 for every positive δ,η, since powers of iterated logs have this strict scale order. Thus there are countably many additional tiers after the fifth-log power union, each dense among its rational parameters.

**Beyond every fixed iterated-log multiplier.** Supply the exact L348 chain A coding x₀=n+2, x_(i+1)=h(x_i) for i<ℓ, x_i>2 until x_ℓ≤2, with pure bounded verification, redundant pairwise monotonicity, and polynomial one-hot representation. It is an extra universal guard input, not an asserted V⁰-total function. Let H(n+2) be the standard first height-to-2, necessarily ℓ for valid standard chains. For fixed integer d≥0 and rational δ=a/b>0 set

    s_d(n)=h^d(H(n+2)),
    G_{d,δ}(n)=b_5(n) s_d(n)^δ,
    guard: supplied chain valid and t^b≥b_5(n)^b h^d(ℓ)^a.

For d=0 use ℓ itself. All powers fixed and pure bounded. If an exceptional small case has s_d=0, the guard is still well-formed, and the finitely many such n are absorbed by hardwired witnesses. Every standard n has a canonical valid chain, so strictness extraction can hardwire it. Standard H is monotone, unbounded, and H(v)=j+H(h^j(v)) whenever H(v)≥j. Since H(v)≤v for nonnegative integer v and fixed j, H(n+2)≤j+b_j(n) eventually for every fixed j. In particular H(n+2)^δ=o(b_j(n)^η) for every fixed j and positive δ,η, by taking one more iteration in the bound. Thus every G_{d,δ} is smaller than every F_{j,η}, j≥6. Each G obeys (1) because s_d→∞ and b_5 H^δ≪L_2. For fixed d, larger δ has larger profile; for successive d, G_{d+1,η}/G_{d,δ}→0 for all positive δ,η since h grows logarithmically.

We verify the padded lower comparison despite possible height jumps. For high-range n with ln(n+2)≥sqrt(ln u), we have h^2(u+2)≤h(n+2) eventually, since the left is O(ln ln u) and the right ≥c sqrt(ln u). By height monotonicity and local iteration law,

    H(u+2)=2+H(h²(u+2)) ≤ 2+H(h(n+2))=1+H(n+2).

Hence H(n+2)≥H(u+2)−1, uniformly, even at jumps. Applying fixed h^d gives s_d(n)≥s_d(u)/2 eventually: for d=0 this is trivial, and monotonicity plus h(v−1)≥h(v)−1 for integers v≥1 keeps the difference ≤1 under each fixed number of iterations. The earlier b_5 comparison now supplies G_{d,δ}(n)≥2^(−1−δ)G_{d,δ}(u). This proves the padding property in §1, without claiming that the quantity U exp(−cG(u)) is monotone across height jumps. The split into high/low logarithmic input sizes is needed for the maximum over all padded cases.

All threshold guards just listed have t_min asymptotic as in §2, by positive fixed-power monotonicity. The guard families for differing rational exponents on a *fixed* base satisfy the pure provable guard implication in V⁰, same supplied parameters t,v (and chain if used). For powers of b_5 this is E349's integer-power comparison. For products b_5 times a power of s (either b_j or h^d(ℓ)), if δ₁=a₁/b₁<δ₂=a₂/b₂ and s≥1, raise the δ₂ inequality to b₁:

    t^(b₁b₂)≥b_5^(b₁b₂) s^(a₂b₁)
              ≥b_5^(b₁b₂) s^(a₁b₂)
              =(b_5^b₁ s^a₁)^b₂.

Therefore t^b₁≥b_5^b₁ s^a₁. For s=0 the weaker guard is automatic, as both numerators positive. This is fixed integer powers, no rational arithmetic symbols. Thus larger exponent gives a logically weaker parity grant (smaller cap). Cross-tier implication need not be proved internally: we explicitly include previous unions in each tier.

## 4. The extended ladder

Set A_4 to E357's fourth-log union, included in TV⁰ and already strictly larger than prior tiers. Define

    V_p = A_4 + P_(F_p),           p rational >1,
    A_5 = union over p>1 of V_p;

then recursively for each integer j≥6,

    W_(j,δ) = A_(j−1) + P_(F_(j,δ)),    δ rational >0,
    A_j = union over δ>0 of W_(j,δ).

Define A_ω=union over j≥5 of A_j. Next recursively for d=0,1,… define

    Z_(d,δ) = B_(d−1) + P_(G_(d,δ)),     δ rational >0,
    B_d = union over δ>0 of Z_(d,δ),     B_(-1)=A_ω.

Finally B_ω=union over finite d of B_d. All unions are deductive finite-proof unions of old-language theories. Each stage includes every previous tier by construction.

Here are the strictness and PMM arguments uniformly. Any single indexed stage is realized in its profile's B_F term hull: its own guarded parity witnesses by §2, all earlier ones by the strict profile comparisons of §3, and J_g/B_α by §1. If its previous union proved the new guarded axiom, a finite proof would use only finitely many earlier tiers and grants. These lie in one earlier stage (for a same-tier finite list choose the smallest rational exponent); for A_4 use the E357 C_γ hull, for which the same approximation inequality gives separation because L_4^γ≫L_5^p. For every subsequent earlier stage, its profile dominates the new profile, contradicting §2. Within one tier, monotone guard implications show inclusion for exponents in reverse order, and §2 shows strictness. Every stage is properly below its own union by choosing a smaller exponent still in the allowed interval. Every union has L⁺ nonproof and excludes F_full: any finite proof lies in one appropriate indexed stage, so the PMM/parity lower bounds apply. Inclusion in TV⁰ holds since every old-language axiom used is a TV⁰ theorem (full prefix parity suffices for all the parity conclusions, irrespective of extra guards). In particular

    A_4 ⊊ V_p ⊊ A_5 ⊊ W_(6,δ) ⊊ A_6 ⊊ W_(7,δ') ⊊ A_7 ⊊ ⋯
        ⊊ A_ω ⊊ Z_(0,δ) ⊊ B_0 ⊊ Z_(1,δ') ⊊ B_1 ⊊ ⋯
        ⊊ B_ω ⊊ TV⁰,

with strict dense rational suborders inside each tier (reverse exponent order). The infinitely iterated union symbols do not denote nonstandard iteration in an object theory; they denote ordinary metalevel countable unions where proofs are finite. In particular even the last displayed B_ω omits bare L⁺ and, assuming standard L₂ truth, gives conditional independence in that strictly stronger old-language theory.

## 5. Boundary

The profile theorem works for any similarly guarded, padded-stable unbounded multiplier of L_5 that remains o(L_2), so the particular sequence is not claimed cofinal among all admissible grants. It does *not* cover a bounded multiplier F=O(L_5). The fixed-depth superpolynomial size recurrence has H=O(L_5) with constants depending on actual depth and size exponent; knowing only F=Θ(L_5) does not give ln K/(U exp(−H))→0 uniformly for arbitrary finite compositions. Nor does it permit gate fan-in n^{Θ(1)}, contrary to a genuine full counting/modular/threshold principle. Overcoming this barrier for J_g plus arbitrarily many large-gate compositions needs stronger structure or restriction estimates, not just changing a log exponent. Nothing here proves the separation in full V⁰(2), VTC⁰, TV⁰ or PV₁, and no new general ACC⁰/TC⁰ circuit lower bound is asserted.
