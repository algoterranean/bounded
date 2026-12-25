# PI-188 · Exact two- and three-parameter orders of intermediate theories

Cycle 370. Dependencies [E349](../results/E/cycle349.md), [E357](../results/E/cycle357.md), [E365](../results/E/cycle365.md), [PI-185](slow_depth340.md), [L356](../results/L/cycle356.md), [PI-36](graded-traces.md). This is a genuinely two-dimensional, partially ordered family rather than another linearly ordered hierarchy. It trades increased circuit size for fixed ordinary depth while retaining polynomial output budgets. It does not assert that any full standard stronger system omitting L⁺ has been established.

## 1. Two old-language computability grants

Let A_4 be E357's finite-proof union of the fourth-log guarded parity tiers, including its earlier PMM axiom J_g and all earlier tiers. Write L_j(u) for j iterated natural logarithms at large u, with harmless small-budget conventions; h is the pure bounded bit-length graph from Z35, D(t,v) the bounded graph of v=2^t. Write b_5(n) for five actual applications of h starting at n+2. All such graph witnesses have fixed bounded number values, as in E357. Standard b_5(n)=L_5(n)/ln 2+O(1).

Fix rational parameters 1<s<p (no dependence on input budget). Introduce two pure guarded old-language axioms.

* J_s^5: for W≥2, 1≤k≤W, a sequence of k full W-permutation matrices, and a supplied pure bounded guard

      exists t,v≤W+2: D(t,v) and t^q≤b_5(W)^a and k≤v,     s=a/q,

  supply the entire marked prefix product array of PI185/L348, with its unchanged pure Boolean verification: identity at layer zero and adjacent Boolean matrix multiplication by the supplied matching. The greatest standard permissible k, denoted k_s(W), satisfies ln k_s(W)=Θ(L_5(W)^s), by taking t=floor(b_5(W)^s) and v=2^t for large W. This exponent is o(L_2(W)), so k_s≤ln W eventually; v≤W+2 and all guards have standard witnesses. Small W are immaterial.

* P_p^5: E357's pure bounded marked parity prefix grant at the fifth bit-length scale: for n≥2, 1≤r≤n, length≤n input X and

      exists t,v≤n+2: D(t,v) and t^q≥b_5(n)^a and h(r)v≤h(n+2),    p=a/q,

  require the same pure marked parity recurrence through r. Its standard largest r, R_p(n), satisfies L_1(n) exp(−C_p L_5(n)^p) ≤ ln R_p(n) ≤ L_1(n) exp(−c_p L_5(n)^p) for suitably chosen fixed positive constants C_p≥c_p, by the E357 bit-length calculation using t_min=ceil(b_5(n)^p). This is a pure *guard*, not assertion of unbounded exponentiation totality.

Both are standard true and are theorems of TV⁰ using full polynomial-size circuit valuation (a polynomial-size ordinary Boolean circuit suffices for the iterated matrix products and parity array). The indices s increase the first cap, while p increases the exponent in the denominator and shrinks the second cap. These directions are provable internally in V⁰ by exactly the fixed-power comparison on the same t,v as L356 and E357: at b_5≥1, t^(q₁)≤b_5^(a₁) implies t^(q₁q₂)≤b_5^(a₁q₂)≤b_5^(a₂q₁) when a₁/q₁≤a₂/q₂, giving t^(q₂)≤b_5^(a₂). The reverse monotone implication holds for the ≥ inequalities. No comparison of different nonstandard iteration heights is needed.

Define

      T_{s,p}=A_4+J_s^5+P_p^5,     1<s<p rational.

We prove that all T_{s,p} are strict extensions of A_4, proper subtheories of TV⁰, omit bare L⁺, and have the exact provability inclusion relation:

      T_{s,p} ⊆ T_{s',p'}    iff    s≤s' and p≥p'.             (★)

In particular the order embeds the rational open triangular region (with the second coordinate reversed) into the old-language deductive theory lattice. This gives many incomparable theories, not merely successive dense chains.

## 2. A two-resource semantic hull

For fixed rational 1<s<p let C_{s,p} be padded nonuniform polynomial-output functions (unary value/length budget u, explicit output marker conventions) having circuits of FIXED depth per function family, ordinary unbounded AND/OR/NOT, arbitrary Boolean gates of fan-in ≤

      exp(L_1(u) exp(−c L_5(u)^p))

for some c>0, and total size at most

      exp(O(L_1(u) exp(C L_5(u)^s)))

for some fixed C>0. Size includes wires; gate truth-table descriptions are uncharged as in E349. Both budgets may be superpolynomial in circuit resources but the input/output LENGTH AND unary number value budgets remain polynomial, exactly as in the previous term-hull construction. We do not assume a uniform circuit generating algorithm.

Finite composition and polynomially many parallel copies preserve this class. For each fixed polynomial intermediate budget v≤poly(u), L_1(v)≤O(L_1(u)); the increasing asymptotic size and gate-cap functions attain their maximal values at at most that enlarged budget. At the upper polynomial budget L_5(poly(u))=L_5(u)+o(1), and its fixed powers have ratio 1+o(1) to the corresponding powers at u. Thus choosing a larger fixed C and smaller fixed positive c absorbs budget rescaling and all fixed constants for any finite list of components. Fixed finite compositions add depths and at most a fixed polynomial factor of sizes (even the product of finitely many stated size bounds is still in this bound); polynomial replication adds O(L_1(u)) to log size. All ordinary polynomial-size bounded-checking, tuple coding, comparison, least-witness selection and pure bounded comprehension stay in the class by the usual explicit padded parallel expansion. In particular the model-theoretic term-hull argument of E316/PI185 applies without any need to name superpolynomial-length strings: each actual function still has polynomial output on its padded arguments. Naming each such standard function and taking true universal axioms in the expanded language, bounded formula absoluteness is supplied by closure under bounded pure checks and bounded least choice. Any finite proof of a guarded pure existential-array result yields a finite covering list of polynomial-output names, whose standard candidates can be checked, least passing selected, and unique designated bit projected in the same class. The hull argument uses no upper bound on the total number of gates in terms of output other than closure and the explicit lower bound below.

The full J_g and all previous PMM guards in A_4 have guard length at most O(L_4(W)). For J_g, evaluate every prefix separately by an unbounded OR of the path conjunctions through its ≤g(W) factors, depth two, size ≤ exp(O(L_1(u) L_4(u))) even charging all polynomially many endpoints/prefixes/budget cases and path wires. Since L_4=exp(L_5), this lies in C_{s,p} for s>1. All previous PMM extension axioms follow from J_g by L356 or are already axioms in the cumulative earlier theories. All previous B_α functions have ordinary fixed-depth circuits at smaller fan-in cap, and all E349/E357 guarded parity grants have fixed-depth padded witnesses at much smaller caps, since L_4(u)^γ≫L_5(u)^p for every fixed γ>0. Thus T_{s,p}'s base A_4 is realized.

J_s^5 itself has a depth-two path expansion: k≤k_s(W)=exp(O(L_5(W)^s)); all k+1 prefix products across all W² entries and for all length cases in a padded budget are polynomially many outputs. Each output has at most W^(k−1) paths of k factors. Counting wires, total size ≤exp(O(L_1(u) exp(C L_5(u)^s))) after a fixed C adjustment. Invalid guards may use default outputs checked by pure bounded operations. P_p^5 has constant depth witness functions using one arbitrary parity gate for each desired prefix bit, fan-in bounded by R_p at each relevant size and padded parallel checking/selection. They satisfy the stated cap after decreasing c. Thus all actual T_{s,p} axioms are realized in the C_{s,p} term hull.

## 3. Both independent circuit obstructions

### PMM

Compose any fixed finite candidate list/ordinary verification and projection in C_{s,p} with the standard hard-native serializer, or evaluate a J_{s'}^5 candidate array projection on its hardwired guard. The total width-W circuit including all endpoint copies has M with ln M=O(U exp(C L_5(W)^s)), U=ln W. Gate bound K uses a possibly smaller fixed c at polynomial descriptor budgets, and depth d is fixed. E349's sufficient bound with T=1+ln(M)/U is now

      H=C_*(1+ln T)λ^d=O(L_5(W)^s).

Indeed ln T≤O(1+L_5^s) and λ^d fixed. Since p>s, we have H=o(L_2(W)), ln(K+2)/(U exp(−H))→0. At k=floor(log₂ W/2) the terminal condition exp(H)<k holds. At k=k_{s'}(W) it also holds for any fixed s'>s because ln k_{s'}=Θ(L_5^s'), and 2≤k≤U² eventually. Those are all E349 sufficient conditions, with its actual width/rank recurrence. Thus neither the hard-native checked L⁺ extraction (whose endpoint must compute PMM by L22) nor a checked complete candidate J_{s'}^5 array extraction at s'>s can succeed in this hull. Consequently

      T_{s,p} ⊬ L⁺,   and   T_{s,p} ⊬ J_{s'}^5 whenever s'>s.

### Parity

For an exact candidate-derived parity circuit with fixed ordinary depth d, deg Δ of a probabilistic F₃ approximation with uniform cube error≤1/8 satisfies

      ln(Δ+2) ≤ O(d[ln(K+2)+ln ln(M+2)]).

This is the E349/PI36 random-linear-form proof with form count O(log M) per ordinary OR/AND, exact arbitrary gate interpolation degree≤K and topological induction/union bound on true Boolean child inputs. It does not require M to be polynomial; M charges the total number of gates including all padded candidate checks. Here ln ln(M+2)=O(L_2+L_5^s), whereas ln(K+2)=O(U exp(−c L_5^p)+1). For fixed rational 1<p'<p, hardwire r=R_{p'}(n) and use its m=r free input bits (with marker outside those bits if needed). Then

      ln(Δ+2)/ln m
        ≤ O(exp(−c L_5^p+C' L_5^{p'})) + o(1) → 0.

The size contribution is negligible since ln m≥U exp(−C' L_5^{p'}) while ln ln M=O(L_2+L_5^s). Thus Δ=m^{o(1)}=o(sqrt m), forbidden by the PI36 parity annihilator bound. For the full parity grant use m=n (or the marked n+1 normalization), giving ln(Δ+2)=o(ln n) likewise impossible. Hence

      T_{s,p} ⊬ P_{p'}^5 whenever 1<p'<p,   and   T_{s,p} ⊬ full prefix parity.

This establishes the needed second independent obstruction without assuming full parity is computationally hard for TV⁰.

## 4. Exact ordering, strictness, and scope

If s≤s' and p≥p' the pure same-guard monotonicity gives both grants of T_{s,p} from T_{s',p'}, with A_4 common. Conversely if s>s', the latter omits J_s^5 by the PMM extraction in §3. If p<p', it omits P_p^5 by the parity extraction. This establishes (★) in both directions. In particular choose rational quadruples 1<s_1<s_2<p_1<p_2; T_{s_1,p_1} and T_{s_2,p_2} are incomparable: the former lacks the larger J grant, the latter lacks the larger parity grant. Varying either coordinate with the other fixed gives dense strict chains inside the permitted triangle. One can also take finite-proof unions along a monotone directed family with each finite set contained in a permitted pair; such a union still omits bare L⁺ and full parity by the two lower bounds. No nonproof is claimed for an arbitrary undirected join crossing the forbidden s≥p boundary. For each T_{s,p}, proper inclusion into TV⁰ follows from the full parity separation. Strict inclusion above A_4 follows because P_p^5 is not provable in A_4: any finite proof lies in one E357 fourth-log hull, whose F₃ approximate log-degree is O(L_5·U exp(−c L_4^γ))=o(log R_p) since L_4^γ≫L_5^p and the preceding proof applies. Thus this lattice fragment extends rather than re-labels the earlier ladder.

All these old-language theories retain unconditional bare positive L⁺ nonproof. Their axioms are standard true; standard truth of L₂, in particular P≠NP, gives conditional two-sided independence. No claim about TV⁰ itself, full V⁰(2), VTC⁰ or PV₁. The new effect is that product-depth strength and parity fan-in strength can vary separately in a rigorously comparable region, producing actual incomparable theories instead of one selected chain. The strictness relies on two different checked-output obstructions in the SAME semantic class, not merely separation of intuitive resource budgets.

## 5. A third coordinate: exact count arrays (mixed parity/ordinary gates)

The same approach admits a genuinely third independent coordinate. This uses the PI36 F₂ majority annihilator lemma, rather than attributing independence simply to gate types. Independently of whether still finer parity tiers are constructed, use the same base A_4 and define Count_q^5 under the identical fifth-log cap guard of P_q^5, but supply the marked exact prefix-count array as one-hot rows Y(i,j), 0≤i≤r, 0≤j≤r. The pure bounded verification demands row 0 at j=0, one marked j per row, and for each adjacent row the old j is retained if X(i)=0, increased by one if X(i)=1. Markers and canonical lengths are polynomial in n, and X outside its length is zero. This is an old-language truth and TV⁰ theorem; the same pure guard monotonicity reverses q. Unique designated last row gives majority of r free bits by an OR over j>floor(r/2). A fixed-depth guarded count candidate uses a single arbitrary Boolean gate on ≤r input bits for each designated equality output coordinate, plus ordinary padded selection. There is no need to assume uniform computability of arbitrary gate truth tables.

For rational 1<s<p<q define

      V_{s,p,q}= A_4 + J_s^5 + P_p^5 + Count_q^5.

Use exactly C_{s,p}'s size exp(O(U exp(C L_5^s))) and fixed-depth bound, but split the arbitrary gates into two types: dedicated XOR/parity gates with fan-in at most exp(U exp(−c L_5^p)), and otherwise arbitrary gates with the smaller bound exp(U exp(−c' L_5^q)). Standard operations remain ordinary. Closure, polynomial padding, and all axioms follow as above: A_4 guarded parity uses dedicated XOR gates (its earlier cap smaller than the new parity cap), proper B_α grants use arbitrary gates at their earlier stretched-log scales (smaller than the new arbitrary cap), J_g and new J_s use ordinary path expansion. The marked P_p^5 uses dedicated XOR gates; Count_q uses arbitrary gates. We name polynomial-output functions with these resource bounds and use exactly the same finite-term extraction. This class is independently closed by the same finite-composition proof, choosing separate positive margin constants.

To exclude L⁺ and every J_{s'}^5 for s'>s, forget the distinction between the two small gate types and treat both as arbitrary with the larger p-cap (the q-cap is eventually smaller because q>p). The E349 restriction proof in §3 applies. To exclude P_{p'}^5 for 1<p'<p and the full parity axiom, again forget the distinction and use F₃ interpolation as in §3. For the count coordinate, work instead over F₂: each dedicated XOR is exactly a linear polynomial even at its huge allowed fan-in. Ordinary OR/AND approximate via O(log M) random F₂ linear forms per gate as in PI36, NOT exact, and other arbitrary gates interpolate with degree≤K_q. Thus fixed-depth approximation with constant cube error gives

      ln(Δ+2) ≤ O(d[U exp(−c' L_5^q)+L_2+L_5^s]).

If the exact candidate Count_{q'}^5 for 1<q'<q is provable, use the m=R_{q'}(n) free-bit input and its unique designated row to get strict majority with Δ=m^{o(1)}=o(sqrt m) since L5^q≫L5^{q'}. PI36's F₂ majority annihilator gives contradiction: multiply the approximate polynomial by a nonzero multilinear F of degree≤floor(m/2)−Δ−1 vanishing on the error set, using dimension (1/2−o(1))2^m. The product vanishes on all weights≤floor(m/2), hence identically zero by triangular evaluation on subsets; F then vanishes on the upper half including errors, and complementing inputs and using the same triangular argument contradicts the nonzero choice. This uses no F₂ parity lower bound (parity is easy over F₂).

Consequently every V_{s,p,q} strictly lies below TV⁰ by full parity, omits bare L⁺, and has the exact order

      V_{s,p,q} ⊆ V_{s',p',q'}    iff    s≤s', p≥p', q≥q'
      (all parameters constrained by 1<s<p<q and 1<s'<p'<q').

Sufficiency is the three same-guard monotonic implications; if any indicated inequality fails, use respectively the PMM, F₃ parity or F₂ majority omission for the latter theory. This proves an embedded three-coordinate rational poset in old-language deductive theory strength. For example increasing s while increasing p or q can produce provably incomparable theories. The V family also strictly extends the corresponding T_{s,p}: T_{s,p} can be realized in this mixed class with any q_0>q (omit the count grant), so F₂ exclusion shows it cannot derive Count_q. Since T includes A_4 strictly, so does V. Any directed finite-proof union whose finitely used generators fit one permitted triple keeps the two endpoint omissions and L⁺ nonproof; no conclusion about arbitrary joins or the full counting theory.

We have thereby separated three independent axes of *provable* bounded array principles, not inferred theory differences from raw circuit budgets. Conditional independence of L₂ uses standard truth exactly as above. The added counting grants are bounded by a strict subpower cap and do not supply unrestricted threshold or full count arrays. Nothing here establishes independence at TV⁰ or any of the original PV₁/NoRef₂ targets.

## 6. Comparison with E365's separate finer parity ladder

E365's classes B_F (fixed depth and log size O(U L_4^a), admissible F≫L_5) also omit J_s^5 for every s>1: its recurrence bound H=O(L_5) is o(ln k_s), and the cap and residual-width conditions are exactly those already checked by E365. Pin the pure guard and extract a checked marked prefix-array projection as in §3. Thus every E365 tier and its finite-proof directed union omit every J_s^5 of this paper; the earlier parity ladder can be strictly extended in its parity coordinate without obtaining these new matching-product principles. Conversely the E365 union contains P_{p'}^5 for all rational p'>1, whereas every T_{s,p} and V_{s,p,q} omits P_{p'}^5 for any fixed 1<p'<p. Therefore both of our grid families are actually incomparable with the entire E365 upper parity union, not just with one another. All compared systems are standard true, proper subtheories of TV⁰, and retain the same bare L⁺ nonproof. We make no assertion that the joint union of these incomparable branches omits L⁺.

Finite controls: `experiments/poset370.py` checks 23,400 adjacent rational guard implications on bounded standard integers and all 2,046 marked count arrays through input length ten, including strict-majority projection. These finite controls do not certify the asymptotic resource comparisons or deductive separations.
