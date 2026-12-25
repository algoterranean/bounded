# E357 — Arbitrarily small depth constants and a stronger near-power hierarchy

Loop15. Builds on E349, PI-185, E316, Z35, and PI-36. We move the cap from a power of the second iterated logarithm in E349 to a power of the **fourth iterated logarithm**, and preserve the earlier nontrivial PMM product axiom J_g. We also give a strict upper separation by the old-language full parity-prefix axiom, rather than leaving the upper inclusion in TV⁰ open for these particular theories. No general nonproof at V⁰(2), VTC⁰, TV⁰ or PV₁ is claimed.

## 1. Flexible depth classes

Write L_j(u) for j repeated natural logarithms with an everywhere positive finite-small-budget convention (e.g. begin with u+C for a fixed sufficiently large constant). All asymptotics are at large u. Fix rational 0<γ<1. Define C_γ to be padded nonuniform polynomial-output functions (unary number arguments, as PI-185) with the following property:

For **every** fixed ε>0 there is a circuit family, polynomial size in padded budget u, of depth ≤ε L_5(u) for all sufficiently large u, with ordinary unbounded AND/OR/unary NOT and arbitrary Boolean gates of fan-in at most

    K(u) = exp(L_1(u) exp(−c L_4(u)^γ))

for some fixed c>0. The family, its polynomial size exponent, the threshold budget, and c may depend on ε. No uniformity is required; the function computed is the same for every implementation. A family may handle small budgets by hardwired circuits.

This differs from requiring one implementation of depth o(L_5 u). It permits leading constant arbitrarily small by choosing a larger *fixed* size exponent. It is preserved under finite composition: choose ε/(4m) in each of the m implementations, and take the minimum positive c after budget changes. For a fixed polynomial budget increase u↦u^a or O(u^a), L_5(u^a)=L_5(u)+o(1), and L_4(u^a)=L_4(u)+o(1). The log of the gate cap changes at most by a constant multiplier times exp(−c(L_4(u)+o(1))^γ); decrease c by a factor of two to absorb the multiplier, since L_4(u)^γ→∞. Size stays polynomial and output padding/length selection adds O(1) layers, eventually absorbed in remaining ε L_5(u). The same closure works for polynomially many parallel copies of a fixed circuit at polynomial budget, bounded number truth/least-witness tests, and comprehension arrays, exactly as PI-185. Thus each C_γ determines an expanded universal term-hull theory satisfying V⁰. We use only fixed finite formulas and standard padded polynomial bounds, not unbounded string quantifier evaluation.

## 2. PMM exclusion with the new cap

Take any purported C_γ circuit for fixed-endpoint PMM(W,k), k=floor(ln W/2), on the full E316 permutation promise. Pick ε>0 strictly less than γ/(2 ln λ), λ=(3+sqrt(5))/2. Copy all endpoint variants, with polynomial size M; the E349 recurrence has T=1+ln(M)/ln W=O_ε(1). The input budget m is a fixed polynomial in W, so after any fixed padding and serializer/projection the selected ε can be reduced beforehand to obtain depth D≤ε L_5(W) eventually, and cap as above with a possibly reduced fixed c.

Put U=ln W. E349 gives H=C_*(1+ln T)λ^D. Since L_5(W)=ln L_4(W),

    H = O_ε(L_4(W)^(ε ln λ)) = o(L_4(W)^γ),
    H = o(ln U),
    ln(K+2)/(U exp(−H)) → 0,
    exp(H) = U^{o(1)} < k.

All hypotheses of E349's depth-fan-in-size tradeoff hold. Note that the hidden constant from T may grow with chosen ε, but is fixed before W→∞; it does not alter the exponent comparison. Therefore PMM is excluded. The same extraction of verified positive L22 full-trace candidates as PI-185 would yield such a circuit, so L⁺ is unprovable in the expanded C_γ universal hull theories. Conditional two-sided independence uses standard truth of L₂, e.g. under P≠NP.

## 3. J_g actually belongs to every new class

PI-185's J_g has cap k≤g(W)≈L_4(W), using its exact pure fourfold bit-length graph with +2 conventions. A straightforward balanced *binary* product has depth O(ln g)=O(L_5(W)), insufficient by itself for an arbitrarily small leading constant. Instead fix any integer t≥2. A t-way Boolean matrix product uses a single AND/OR pair of layers:

    (A_1⋯A_t)(i,j)
      = OR over (i_1,…,i_(t−1)) in [W]^(t−1)
           AND(A_1(i,i_1), A_2(i_1,i_2), …, A_t(i_(t−1),j)).

Across all coordinates its gate count is O(W^(t+1)) and its depth is two. Partial blocks can be padded by identity. A balanced t-ary tree gives each prefix product in depth ≤2 ceil(log_t(g(W)+1)), computing the k+1 prefix products in parallel with polynomial total size (t fixed). All designated output bits together satisfy the unchanged pure J_g matrix. At padded budget u, run every possible relevant (W,k)-case in parallel, select by encoded lengths with O(1) extra depth, and use poly-many cases. Its maximum depth is ≤(2/ln t)L_5(u)+O_t(1): indeed ln(g(u)+1)=L_5(u)+O(1), and g is bounded eventually by a fixed multiple of L_4. For any prescribed ε>0 choose t>exp(4/ε), so this is ≤ε L_5(u) eventually. No extra arbitrary Boolean gates are needed. Thus J_g has C_γ witnesses for every γ. This depth reduction by fixed-arity block multiplication, with a variable but fixed polynomial size exponent, is what permits moving from the third to fourth iterated log cap.

The proper B_α interpreter grants and all E349 P_β grants are also in C_γ: they have fixed-depth witness families (Z297 and E349), and their bounded fan-ins are eventually dominated by the new cap, since L_2(u)^β≫L_4(u)^γ. In particular we are extending the entire E349 old-language chain simultaneously, not merely adding an isolated larger cap to V⁰.

## 4. Pure guarded axioms and strictness

Let A denote T_*+{P_β : rational 0<β<1}, i.e. the old-language finite-proof union of E349 theories. For j=3,4 and rational γ=p/q∈(0,1), define b_j(n)=h iterated j times on n+2, with h the Z35 pure bounded graph of bit length. Let Q_{j,γ} be the marked parity-prefix-array axiom of E349 but with pure guard

    n≥2, 1≤r≤n,
    exists t,v≤n+2: D(t,v) and t^q≥b_j(n)^p and h(r)v≤h(n+2),

where D(t,v) is Z35's bounded graph of v=2^t. All powers outside D are fixed integer powers. No unrestricted exponentiation totality is asserted. The graph witnesses exist at the necessary standard values: t_min=ceil(b_j^γ), v=2^t_min≤n+2 eventually (indeed t_min=o(ln n)); floor(h(n+2)/v)→∞. Thus the greatest standard permissible r, R_{j,γ}(n), has

    ln R_{j,γ}(n)
       = Θ(L_1(n) exp(−c_(j,γ) L_j(n)^γ + O(1)))

where c_(j,γ)>0. This follows from b_j(n)=L_j(n)/ln 2+O(1), t_min=b_j^γ+O(1), and the floor of h(n+2)/v specifying the greatest bit length. The function name for R is not introduced as a total function in the weak base; it is only the standard asymptotic analysis of the guard.

As in E349, Q_{j,γ} has witness circuits of depth O(1), fan-in at most R_{j,γ}(n) (one gate for each prefix parity), and polynomially many padded length cases. The cap bound remains valid at every smaller n≤u by eventual monotonicity of L_1(n)exp(−c L_j(n)^γ), decreasing c to absorb finite small cases and polynomial budget changes. Q_{4,γ} is in C_γ directly. Every Q_{3,η} is in every C_γ, by L_3^η≫L_4^γ.

The **third-log** class B_η consists of padded polynomial-size families with depth o(L_4(u)), cap exp(L_1(u)exp(−c L_3(u)^η)), η fixed rational in (0,1), c>0 fixed per function. Ordinary finite composition/quantifier closure is immediate (same as E349). E349 recurrence gives H=exp(o(L_4))=L_3^{o(1)}=o(L_3^η), so PMM and L⁺ exclusion likewise apply. This class contains A including J_g (depth O(L_5)=o(L_4)), and Q_{3,η}.

For fixed j, and γ₁<γ₂, Q_{j,γ₁} implies Q_{j,γ₂} already in V⁰ plus its guard axiom: the same t,v work by fixed powers, since t^(q₂)≥b_j^(p₂) implies t^(q₁q₂)≥b_j^(p₂q₁)≥b_j^(p₁q₂) and hence t^(q₁)≥b_j^(p₁). For cross-j ordering one may avoid delicate nonstandard asymptotic comparisons entirely by explicitly cumulating axioms in the definitions:

    S_η = A + Q_{3,η},
    A_3 = A + all Q_{3,η} for rational 0<η<1,
    U_γ = A_3 + Q_{4,γ}.

These are old-language theories, all included in TV⁰ because full prefix parity and J_g are TV⁰ theorems.

### Strictness and upper bound

The E349 F₃ probabilistic simulation gives an approximating polynomial of constant error ≤1/8 and degree Δ for any such polynomial-size witness family, with

    ln(Δ+2) ≤ O(D[ln(K+2)+ln ln(n+2)]).

For fixed n with m=R_{j,γ}(n), fix r=m, embed m free bits of X and set unused bits zero (or place the designated marker beyond them). The last parity-prefix coordinate is actual parity on those m uniform free bits. The PI-36 annihilator lower bound excludes degree o(sqrt(m)). The approximation inequality follows by random linear forms per ordinary gate, O(log M) forms suffice for the global fixed-input union bound, exact F₃ multilinear representation for arbitrary finite gates of degree ≤K, and at most D compositions. For C_γ one can take any fixed ε implementation here, giving D=O(L_5), so the bound applies regardless of the possible dependence of c and size on ε.

* Every Q_{3,η} is unprovable in A: if provable, a finite proof uses finitely many P_β and is contained in an E349 N_β₂ hull for their smallest β₂ (or any if none). Its log-degree divided by ln R_{3,η}(n) tends to zero, since L_2^β₂≫L_3^η and D=o(L_3); finite-term checked witness extraction contradicts parity. Therefore A⊊S_η.
* For η₁<η₂, S_{η₂}⊆S_{η₁} by guard implication. Extraction from the B_{η₂} hull for a purported Q_{3,η₁} proof gives ratio of log-degree to ln m bounded by O(D exp(−cL_3^η₂+C L_3^η₁))+o(1)→0. Thus inclusion strict.
* A_3 is the increasing finite-proof union of S_η, and each S_η is strictly contained in A_3 by rational density and a lower exponent. Every Q_{4,γ} is unprovable in A_3: any finite proof lies in one B_η hull, and L_3^η≫L_4^γ makes the same log-degree ratio go to zero. Thus A_3⊊U_γ.
* For γ₁<γ₂, U_{γ₂}⊆U_{γ₁} by guard implication. A purported proof of Q_{4,γ₁} from U_{γ₂} would extract a witness circuit in C_{γ₂} (all A_3 grants are contained). Its log-degree ratio is O(D exp(−cL_4^γ₂+C L_4^γ₁))+o(1)→0. Hence the inclusion is strict.
* Let A_4 be the finite-proof union of U_γ. The old-language **full prefix parity array** axiom F (same marked recurrence, for every r≤n, no subpower guard) is unprovable in A_4. If proved, a finite proof lies in one U_γ with smallest γ. In C_γ extract an exact circuit for parity on m=n free bits. Here ln(Δ+2) ≤ O(L_5(n)·L_1(n)exp(−cL_4(n)^γ)+L_5(n)L_2(n)) =o(ln n). Thus Δ=n^{o(1)}=o(sqrt(n)), contradiction. F is a theorem of TV⁰ (and the usual parity-prefix axiom of V⁰(2)). Thus the inclusion A_4⊆TV⁰ is strict, as is each earlier inclusion into TV⁰. In particular TV⁰ upper strictness for these subtheories does not require settling L⁺ at TV⁰; the separating sentence here is F, not L⁺. We do not assert containment of J_g in V⁰(2), nor strict inclusion of any theory into V⁰(2); we only exclude its full-prefix parity axiom.

All the witness-extraction steps check the fixed pure bounded recurrence, select a first successful finite candidate, and take a specified unique output bit in the standard model. The approximation therefore applies to an actual exact parity circuit, not to a hypothetical arbitrary proof witness without validation. All Q axioms are standard true. Each hull preserves L⁺ nonproof by the PMM argument, hence so do the finite-proof unions.

We have obtained two additional dense tiers, with strict cuts:

    T_* ⊊ ... E349 rational levels ... ⊊ A
         ⊊ S_(η₂) ⊊ S_(η₁) ⊊ A_3
         ⊊ U_(γ₂) ⊊ U_(γ₁) ⊊ A_4 ⊊ TV⁰
    for 0<η₁<η₂<1 and 0<γ₁<γ₂<1.

The ellipsis denotes strict ordering within that earlier chain, not density across A or A_3. Bare L⁺ remains unprovable in A_4 and every displayed subtheory. Standard truth of L₂ gives conditional independence. No upper bound near full threshold/modular gate power has been proved; arbitrary extra gates remain subpower fan-in and no generic modular switching is asserted. Extending farther by naively replacing L_4^γ with L_5^γ is not covered: even the flexible depth constant argument yields H polynomial in L_4, not automatically smaller than a fixed power of L_5. New restriction or witness computation savings would be needed.

External proof, no Lean formalization or external novelty claim.
