# L348 · A dense old-language chain strictly beyond the proper-stage union

**Result.** Let U be the finite-proof union of V⁰+B_ξ for rational ξ<1, in PI185's old two-sorted language. For each rational 0<a<1 there is a true prefix-evaluation axiom J_a such that

    U ⊊ T_a := U+J_a ⊊ T_b := U+J_b ⊆ TV⁰     (0<a<b<1).

Each T_a leaves bare L⁺ unprovable; hence with the usual standard-truth assumption on L₂ (P≠NP suffices), the same conditional independence holds at every stage. This is a strictly ordered dense family beyond U, not simply more fixed B_ξ stages. The upper comparison into TV⁰ is non-strict; no claim that TV⁰ itself fails to prove L⁺. The chain is dense as an indexed suborder, not necessarily dense in the entire lattice of intermediate theories.

## 1. Guarded logarithmic iteration and exact scale relations

Use the standard integer bit-length map h(v) (Z35 pure bounded graph). For W≥3 define x₀=W, x_{j+1}=h(x_j), until the first x_ℓ≤2. For W≤2 take ℓ=0. Let H(W)=ℓ and for rational 0<a<1 put

    m_a(W) = floor((1-a)H(W)),
    g_a(W) = x_{m_a(W)}.

Since h is nondecreasing and strictly reduces every v≥3, H is nondecreasing, unbounded, and H(x_j)=ℓ-j. In particular

    H(g_a(W))=ceil(a H(W)).

The following elementary properties hold (all asymptotic comparisons in standard integers):
1. Each g_a(W)→∞. For large W, m_a(W)≥4, so g_a(W)≤h⁴(W)≤O(log log log log W+1). Thus log(g_a(W)+2)=o(log log log W).
2. For fixed 0<a<b<1 the index gap d=m_a-m_b=ceil(bℓ)-ceil(aℓ)→∞. Exactly h^d(g_b(W))=g_a(W). For any fixed exponent M>0, log g_b(W) / g_a(W)^M→∞: eventually d≥2, and the inverse of integer bit length obeys v≥2^{h(v)-1} for v>0, so log g_b(W)≥c · 2^{g_a(W)-1} once g_a(W) is large (intervening iterates only increase in reverse). In particular exp(Cg_a(W)^M)=o(g_b(W)) for any fixed C,M>0.
3. Polynomial-padding robustness: for any fixed C≥1, h²(u^C)≤h(u) for sufficiently large u, hence H(u^C)≤H(u)+1 by monotonicity and iterating h. If W≤u^C, then H(g_a(W))≤ceil(a(H(u)+1))<ceil(b H(u))=H(g_b(u)) for sufficiently large u. Since H is nondecreasing, this proves uniformly g_a(W)<g_b(u) for every W≤u^C. A polynomial with constant coefficient is absorbed in a larger C. This padding result does NOT claim stability of g_a itself under polynomial padding, which could fail at iteration-height jumps.

## 2. Pure old-language formulation without assuming totality of log-star

A guard includes an EXTRA supplied string A encoding the chain x₀,...,x_ℓ in one-hot rows: positions (i,v) range over 0≤i,v≤W; each row i≤ℓ contains precisely one marked value v≤W. Its canonical length is polynomial in W. The pure bounded-number guard checks ℓ≤W, x₀=W, x_i>2 for i<ℓ, x_ℓ≤2, and each adjacent pair obeys the Z35 graph of h. Include explicit pairwise monotonicity x_i≥x_j for i≤j≤ℓ, a redundant standard condition that simplifies formal inclusion. Every standard W has a canonical valid chain; standard valid guards identify exactly this chain. No assertion of its totality in V⁰ is needed.

For fixed rational a=p/q, define the index m by q m≤(q-p)ℓ<q(m+1), a bounded arithmetic relation. The guard for J_a includes 1≤k≤x_m. The axiom asserts that, for every such guard and every input of k full W×W permutations, there exists the canonical complete prefix-product array Y, verified by the pure bounded PI185 matrix: identity row at layer zero, recurrence Y_{t+1}(i,j) ↔ ∃v<W (Y_t(i,v) ∧ X_{t+1}(v,j)), all canonical bounds and marker/default conditions as in PI185. All string witnesses are bounded polynomially in supplied sizes; the matrix after the output existential quantifier is pure bounded-number. Standard verification uniquely determines all designated output bits.

If a<b, then every J_a guard implies a J_b guard on *the same* supplied chain and permutations: m_b≤m_a by elementary bounded integer arithmetic with fixed denominators, so x_{m_b}≥x_{m_a} by the explicit monotonicity conjunct. Thus V⁰+J_b proves J_a. TV⁰ proves these prefix arrays by its full polynomial-size circuit evaluation/computation existence as in PI185, irrespective of the slow guard. There is no need to prove the existence of the logarithmic chain to establish any such implication.

## 3. Padded named hulls below a fixed upper guard

For each rational 0<b<1 let C_{<b} be the class of padded nonuniform functions with polynomial output/size, the PI185 ordinary AND/OR/NOT and extra gates of fan-in exp(O((log u)^ξ)) for some fixed ξ<1 per family, and depth O(log(g_c(u)+2)) for some fixed rational 0<c<b per family. Here u is the common unary-magnitude/length budget; small budgets hardwire.

This class has the exact closure required by the E316/PI185 term hull. For a finite composition or fixed pure bounded formula take a rational c' strictly between the maximum of its finitely many c parameters and b. Every intermediate polynomial budget ≤u^C is absorbed by g_{c'}(u) by §1(3); fixed-many depths add only a fixed factor. Polynomially many parallel copies add polynomial size and constant-depth selection, preserving the bound; the ξ parameter can be chosen as the maximum of the finite set, still <1. In particular the bounded-number truth and least-choice tests, comprehension arrays and elementary-extension term hull argument of PI185 hold verbatim with this explicit closure. All fixed proper B_ξ named functions belong to the class (constant depth).

For a<b, J_a is realized by a function in C_{<b}. For each padded input budget u, hardwire all possible width/layer count cases W,k≤u^C with k≤g_a(W); cases not satisfying the guard output default. Compute the complete prefix-product array by balanced Boolean matrix multiply trees independently for every prefix. Each multiplication uses constant-depth Boolean AND/OR and polynomial size; each prefix has depth O(log(k+1)); packed arrays and polynomially many cases give polynomial size. The supplied chain guard can be tested by pure bounded verification and the case output selected in constant additional depth. For an intermediate rational a<c<b, §1(3) bounds all case depths by O(log(g_c(u)+2)). Pure verification gives realization in the term hull. No claim of uniform algorithms for these named padded functions.

## 4. Separation by the actual growing-depth recurrence

Suppose T_a proves J_b for a<b. The term hull of C_{<b} satisfies T_a by the previous section. As in E316 and PI185, finite term covering of standard guarded inputs, followed by pure checking and least passing candidate selection, yields a polynomial-size named circuit in C_{<b} for J_b's designated prefix-product bits. Hardwire the standard chain A and k=g_b(W), W,ℓ; A has polynomial length, and the unary size and full input length all fit a fixed polynomial in W. Absorb this rescaling into some rational c<b, giving depth D(W)≤K log(g_c(W)+2) for a fixed K; use fixed gate-fan-in exponent ξ<1 and size exponent. Its last (1,1) bit computes fixed-endpoint PMM on the full matching promise, by uniqueness of the checked recurrence. All side conditions for PI185 apply: k≤log W for large W, and D=o(log log log W) by §1.

The actual PI185 recurrence, not merely its coarse uniform little-o bound, gives H_i≤C₁·4^i and therefore

    r_D ≤ exp(C₁·4^D) ≤ exp(C₂ g_c(W)^M)

for fixed C₂,M. Here H_i denotes max log residual-width-loss/query-height (not the guard iteration count). By §1(2) this is o(g_b(W))=o(k). The remaining width exceeds two, so the final PMM adversary changes an unqueried matching layer and contradicts correctness. Thus T_a does not prove J_b. The argument permits any fixed depth constant K and all individual fixed proper ξ scales in the finite proof, and crucially checks the terminal query-height condition for extremely slow k.

Also U does not prove any J_a: fixed-depth extraction in E316's proper-stage hull gives a constant final query height, while g_a(W)→∞ and g_a(W)≤log W. The same hardwired standard chain and unique-output projection suffice. Consequently every displayed inclusion between consecutive or nonconsecutive indexed levels is genuinely strict.

## 5. Bare L⁺ boundary and limitations

For each a choose b>a. C_{<b} contains all functions needed for T_a and is a subclass of SlowDepth, by §1(1). PI185's finite cover and L22 serialization therefore imply T_a cannot prove bare L⁺, unconditionally. Standard truth of L₂ supplies the same conditional two-sided independence under P≠NP. Moreover the finite-proof union over all T_a also leaves bare L⁺ unprovable because any one proof would lie in a single level, by the established monotonic implications. We do not assert strictness of that union into TV⁰, nor that any J_a gives an unrestricted counting/threshold principle, nor that any arbitrary stronger extension preserves nonproof. The upper endpoint remains open. The proof is external circuit/term-hull reasoning using PI185's restriction lemma, not a Lean formalization of that lemma or of the hull.

**Audit dependency:** the E316/PI185 switching and finite-cover argument must hold for the full paired-matching promise and the named-function padded conventions therein. The additional guard chain is supplied as a standard input and hardwired during extraction; its existence is not silently added as a V⁰ theorem. The fractional cap uses iteration count, not ordinary fractional powers of a log, because the latter would not dominate exp(Cg_c^M) for arbitrary fixed M.
