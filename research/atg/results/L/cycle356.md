# L356 · One ordered ladder, and an unconditional strict upper bound into TV⁰

**Result.** To distinguish the two overloaded subscript notations, write S_a=U+J_a (L348), T_*=U+J_g (PI185), N_β=T_*+P_β (E349, not its circuit-class notation). Take a,b,β₁,β₂ rational in (0,1), a<b and β₁<β₂. Put S=⋃_a S_a and N=⋃_β N_β, where unions are finite-proof unions of theories. Then

    U ⊊ S_a ⊊ S_b ⊊ S ⊊ T_* ⊊ N_β₂ ⊊ N_β₁ ⊊ N ⊊ TV⁰.

The inner comparisons S_a⊊S_b and N_β₂⊊N_β₁ are previous results. The new comparisons are S⊊T_* (with formal V⁰ implications checked below) and N⊊TV⁰, the latter by a full parity axiom, **unconditionally**, without proving either direction of the SAT independence statement in TV⁰ itself. Every displayed theory except TV⁰ has the previously established L⁺ nonproof; conditional two-sided independence needs the standard-truth assumption on L₂. No claim that the entire displayed order is dense across the two union cuts or T_*, no claim of an upper TV⁰ independence theorem, and no claim of inclusion of all these theories in V⁰(2), VTC⁰, or PV₁.

## 1. Formal inclusion of each S_a in T_*

Use the same graph h for ordinary bit length as Z35. Recall that in V⁰ the bounded exponent graph D(i,v) has functionality, D(0,1), the successor law and descent from positive powers. For x>0, the bit-length graph is given by a power v with D(h(x)−1,v) and v≤x<2v; for zero use its fixed convention. Existence of such v and exponent, bounded by a fixed polynomial of x, follows from the bounded-power argument in Z35; no totality of unrestricted exp is invoked.

Here are the two local order facts used in V⁰. For positive x≤y, if their two exponent witnesses have exponents e_x>e_y, descent of the witness for e_x to e_y+1 and uniqueness of powers gives v_x≥2v_y. This contradicts v_x≤x≤y<2v_y. Thus h(x)≤h(y). The zero case is immediate with the ordinary h(0) convention, and throughout the relevant positive iteration chains zero occurs only at very small initial width if at all. Also for each fixed standard B≥1, h(x)≤B implies x<2^B (for x>0 by the same comparison to the fixed witness 2^(B−1), and trivially at x=0). Only the fixed numeral 2^B is used in this statement. Arbitrarily many fixed powers in the metaproof are not a total exponentiation assertion in the object theory. The descent comparison can be formalized by Σ^B_0 bounded induction on the interval of exponents, keeping value witnesses bounded by the larger supplied witness; each predecessor power is half its successor, hence within that bound.

For a=p/q, consider an arbitrary valid J_a input, including its supplied chain A=(x_i)_{i≤ℓ}, index m=floor((q−p)ℓ/q), width W and k≤x_m. The graph of J_g is the positive-width fixed computation

    y_1=h(W+2), y_{j+1}=h(y_j+2) (1≤j<4), g=max(1,y_4).

Any stipulated finitely many small-value conventions only change a finite set, handled by the bounded case below. If m≥4 then ℓ≥4 and each x_0,…,x_4 is defined by A. Four applications of monotonicity and x_0=W establish x_j≤y_j for 1≤j≤4. The explicit pairwise monotonicity conjunct in the supplied guard yields x_m≤x_4≤g. Thus the old J_g axiom applies to precisely the original W,k and original matching input. Its output is already the required J_a array (same PI185 verification; any trivial marker differences use bounded comprehension). No chain existence proposition or uniform computation of the long height is involved.

If m<4, then (q−p)ℓ<4q, so ℓ is bounded by a fixed standard C=4q, for example. This is a direct consequence of the fixed-denominator floor graph in V⁰, not an asymptotic statement. Starting x_ℓ≤2 define the fixed metalevel numerals B_0=2 and B_{j+1}=2^{B_j} for j<C. Unroll the local inverse bound h(x_i)≤B_j⇒x_i<2^{B_j} for at most C gates; equivalently reason by the finite disjunction ℓ=0,…,C and its chain equations. Hence W≤B_C and k≤W≤B_C. V⁰ proves existence of the full prefix product for every matching input and k≤a fixed numeral B: for t=0 use identity; for t=j with 1≤j≤B use the fixed bounded formula

    ∃v_1,…,v_(j−1)<W: X_1(i,v_1) ∧ X_2(v_1,v_2) ∧ … ∧ X_j(v_(j−1),l).

For j=1 use X_1(i,l). The finite disjunction over j gives a single pure bounded-number formula in (t,i,l), and bounded comprehension builds the marked array. Each adjacent recurrence follows by splitting the last factor in the finite existential conjunction (all t≤B dealt with by the same fixed finite disjunction). This works uniformly in W, so a finite exceptional convention for small W is also absorbed. Neither a truth table over all inputs nor any strong base recursion axiom is needed. The proof can be enormous as a function of the rational a's fixed denominators; theory inclusion asks only for a finite proof for each fixed a separately.

Hence V⁰+J_g proves J_a for every rational a; adjoining U gives S_a⊆T_* and consequently S⊆T_*. The union is defined deductively, so any finite proof using different J_a lies in one S_b whose rational index is at least all the used indices.

## 2. Strictness at the limit S

Suppose S_a proves J_g; fix a<b<1 and use L348's padded class C_{<b}, whose hull realizes S_a. The finite-term covering, exact pure recurrence check and first passing selector produce an exact PMM circuit with k=g(W), polynomial size, fixed stretched-log fan-in, and depth D≤K log(g_c(W)+2) for some fixed c<b after absorbing all polynomial budgets into a slightly larger rational parameter still below b. On standard W, h⁴(W)≤g(W) by monotonicity above, while m_c=floor((1−c)H(W))→∞. For large W, m_c≥6. The exact identity h^(m_c−4)(h⁴(W))=g_c(W) with m_c−4≥2 gives

    ln g(W) ≥ ln h⁴(W) ≥ (ln 2)(2^{g_c(W)−1}−1).

Indeed h⁴(W)≥2^(h⁵(W)−1), h⁵(W)≥2^(h⁶(W)−1) and h⁶(W)≥g_c(W). This dominates every fixed power of g_c. Consequently exp(C₁ g_c^M)=o(g(W)) for arbitrary fixed C₁,M. The actual PI185 recurrence gives r_D≤exp(C₂4^D)≤exp(C₃ g_c^M), so r_D=o(k). The other PI185 conditions hold: D=o(log log log W), k≤log W eventually, polynomial size, fixed gate exponent ξ<1. Residual width remains ≥2 and the unused-layer transposition contradicts exact PMM. Thus every S_a omits J_g. If S proved J_g, the proof would lie in some S_a by monotonicity and finiteness, impossible. This gives S⊊T_*. S_a⊊S follows from S_a⊊S_b for a<b. In particular the limit of the fractional-height grants is strictly weaker than the fixed-four-bitlength grant, even though both have growing depth.

## 3. Strict upper cut N⊊TV⁰, using full parity not SAT

Define P_full in the old language by the same pure verification as E349's P_β, with cap guard removed: for all n≥2 and X of length ≤n there exists marked Y coding all parities through n, with Y(0)=0, Y(i+1)=Y(i) XOR X(i) for i<n and the canonical marker/default conditions. TV⁰ proves this: the full polynomial-size Boolean circuit of successive XORs (each XOR an ordinary constant-size Boolean gate circuit) and its designated intermediate outputs are supplied by its full circuit evaluation principle. It is also the ordinary full prefix parity axiom up to repacking. No claim that all of TV⁰ is consistent with ¬L⁺ is made.

Suppose N_β proves P_full. The corresponding E349 named near-power circuit term hull satisfies N_β. Extract finite candidate terms, verify the pure bounded matrix and select the first passing candidate in the same padded class, obtaining the unique designated last bit. At standard budget polynomial in n, choose n free bits X(0),…,X(n−1). An exactly fixed length if needed can be enforced by a marker *outside* these n free positions (equivalently use an instance n+1 and fix its last input bit to 1, complementing the final parity); this leaves n independent bits and only constant budget change. Hence a circuit in the same class computes full parity on n independent bits.

Let U_n=ln n, polynomial size M and D=o(ln ln U_n), ln(K+2)=O(U_n exp(−c(ln U_n)^β)+1) with c>0 fixed after polynomial padding. E349/PI36's F3 approximation obtains a polynomial of uniform cube error ≤1/8, whose degree Δ satisfies

    ln(Δ+2) ≤ O(D[U_n exp(−c(ln U_n)^β)+ln U_n]).

Dividing by U_n gives o(1), since exp(−c(ln U_n)^β) overwhelms ln ln U_n and ln U_n/U_n→0. Thus Δ=n^{o(1)}=o(sqrt n). PI36's degree-annihilator argument rules this out for parity (as independently checked in X355). This is an unconditional contradiction. Therefore P_full is not provable in any N_β. Each N_β is contained in TV⁰ by E349 and is proper because TV⁰ proves P_full.

For a finite proof from N, only finitely many β occur; the smallest of them entails all their grants by E349's pure guard implication. P_full would then be provable in that N_β, impossible. Thus N⊊TV⁰ unconditionally. Likewise N_β⊊N because there is a smaller positive rational β' with N_β⊊N_β'. Combined with §1–2 and prior L348/E349 strictness, this establishes the full ladder above. By the same finite-proof argument N omits bare L⁺; this does not transfer to TV⁰ merely because its full parity axiom is missing below. In particular the main open stronger-theory independence problems remain open.

## 4. Further refinement of the fractional-height / fixed-four gap

There is in fact another dense chain strictly inside the limit gap S⊊T_*. The following gives a separate, explicit construction rather than calling the earlier displayed ladder dense across that gap.

For rational δ=p/q in (0,1) let b_δ(W)=x_{j_δ}, where j_δ=floor(H(W)^δ). Its old-language guard uses exactly L348's supplied A and the fixed-power inequalities j_δ^q≤ℓ^p<(j_δ+1)^q, with 0≤j_δ≤ℓ, as well as 1≤k≤x_{j_δ}. Define I_δ by the identical marked prefix array conclusion, and F_δ=U+I_δ. No totality of the iterated h chain is assumed. The new index has a bounded floor root given ℓ (bounded maximality of j with j^q≤ℓ^p); this is pure bounded arithmetic, not a new total function axiom.

**Internal inclusions.** For δ₁<δ₂ and ℓ≥1, the same fixed-power law comparison as E349 proves j_δ₁≤j_δ₂: raising the inequality for j_δ₁ to q₂ gives j_δ₁^(q₁q₂)≤ℓ^(p₁q₂)≤ℓ^(p₂q₁), so j_δ₁^q₂≤ℓ^p₂. The upper inequality at j_δ₂ and integer monotonicity then give the desired index order. When ℓ=0 both root values are zero. Explicit chain monotonicity gives I_δ₁⇒I_δ₂.

For fixed a=p_a/q_a and δ=p/q, every sufficiently large *object-theory* ℓ satisfies j_δ≤m_a. To make the finite threshold explicit, put d=q_a−p_a≥1. For ℓ≥2q_a, the floor relation implies 2q_a m_a≥dℓ≥ℓ. Then (2q_a)^q m_a^q≥ℓ^q. For ℓ≥(2q_a)^q (a fixed numeral), ℓ^(q−p)≥(2q_a)^q since q−p≥1. It follows by integer cancellation that m_a^q≥ℓ^p≥j_δ^q and so j_δ≤m_a. Remainder cases have ℓ bounded by a fixed numeral, hence W bounded by the inverse-power reasoning of §1 and their J_a conclusions hold already in V⁰. Thus V⁰+I_δ proves J_a for *every* fixed a, giving S⊆F_δ. Similarly, if j_δ≥4 then x_{j_δ}≤x_4≤g(W). If j_δ<4 then ℓ^p<(j_δ+1)^q≤4^q, hence ℓ<4^q for p≥1; this bounds W, so §1 applies. Hence F_δ⊆T_*.

**Exact scale and closure.** Standard H(b_δ(W))=H(W)−floor(H(W)^δ)=:f_δ(H(W)). For δ₁<δ₂ the difference f_δ₁−f_δ₂→∞; both f_δ→∞ and their indices tend to infinity. Thus b_δ→∞, eventually b_δ≤h⁴(W), and log(b_δ+2)=o(log log log W). After at least two extra bitlength iterates, exp(C b_δ₂(W)^M)=o(b_δ₁(W)) for all fixed C,M, by the same inverse-power estimate as L348. For polynomial padding, f_δ is nondecreasing on nonnegative integers (on positive integers (l+1)^δ−l^δ≤1 by concavity; the first increment is exactly one). When W≤u^C, H(W)≤H(u)+1 eventually, whence

    H(b_δ₂(W)) ≤ f_δ₂(H(u)+1) < f_δ₁(H(u)) = H(b_δ₁(u))

for fixed δ₁<δ₂ and all sufficiently large u. This uniform padded comparison does not assume stability of b_δ under a fixed polynomial change itself.

For δ₁<δ₂ choose d with δ₁<d<δ₂. Use padded polynomial-output names with the usual ordinary gates, arbitrary gates at any per-family fixed stretched-log exponent ξ<1, and depth O(log(b_e(u)+2)) at some fixed rational e>d per family. Finite composition and polynomial copies preserve this class: choose a common rational e' strictly between d and the minimum of the finitely many used e, then use the proved padding inequality, exactly as in L348. The I_δ₂ grant is realized by balanced Boolean matrix products, with polynomial padding and pure check. All proper B_ξ stage functions are realized at constant depth. Thus the hull realizes F_δ₂, with all S_a already logical consequences, not independently assumed. If F_δ₂ proved I_δ₁, extraction in this class and padding gives exact PMM at k=b_δ₁(W) using depth D≤K log(b_e(W)+2), e>d>δ₁. PI185's actual recurrence gives r_D≤exp(C b_e^M)=o(k), while all other hypotheses follow from the slow depth and k≤log W. Contradiction. Hence F_δ₂⊊F_δ₁.

Combining the inclusions and choosing one index strictly between δ and 1 and another between 0 and δ proves S⊊F_δ⊊T_* for every δ. Moreover F=⋃_δ F_δ is itself strictly below T_*: if F proved J_g, finite proof and monotonicity yield a single F_δ proving it, contrary to F_δ⊊T_* (as T_*=U+J_g). F_δ⊊F by density and a smaller δ. All F_δ and F omit L⁺ as subtheories of T_*. This yields another dense indexed suborder, with its own still-proper union cut, rather than resolving density of the lattice of theories or fully characterizing the interval.
