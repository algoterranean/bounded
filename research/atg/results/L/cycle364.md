# L364 · Counting tiers strictly beyond the entire fifth-log parity union

**New result.** Guarded counting and guarded parity at the same numerical width are not interchangeable proofs. By separating bounded XOR gates from arbitrary bounded Boolean gates in named circuit hulls, we can add genuinely stronger *counting* principles even after adjoining all earlier guarded parity grants, while preserving the PMM barrier. The circuit size is allowed to be superpolynomial but output and unary number sizes remain polynomial. This has a separate arithmetic comparison mechanism from the E365 parity-cap extension.

Let A₄ be the entire E357 fourth-log parity union (containing T_* and the earlier unions). Write Q_{j,θ} for E357's old-language marked parity-prefix grant with j-fold bit-length graph and exponent θ. Define A₅=A₄+{Q_{5,p}: rational p>1}, exactly the fifth-log parity union discussed in the handoff; the hull construction below also directly realizes those fifth-log grants and does not rely on a new parity separation theorem. For 0<γ<1 and p>1 rational, let C_{j,θ} be the corresponding **count-prefix** grant (defined below). Set

    T4_γ = A₅ + C_{4,γ},        B₄ = ⋃_γ T4_γ,
    T5_p = B₄ + C_{5,p},        B₅ = ⋃_p T5_p.

All unions are finite-proof unions of theories. For 0<γ₁<γ₂<1 and 1<p₁<p₂ we have, unconditionally,

    A₅ ⊊ T4_γ₂ ⊊ T4_γ₁ ⊊ B₄ ⊊ T5_p₂ ⊊ T5_p₁ ⊊ B₅ ⊊ TV⁰.

In particular there are two more dense tiers in the indexed suborders, now in counting strength over the *entire* fifth-log parity union. Each theory through B₅ has bare L⁺ unprovability; conditional two-sided independence still requires the standard-truth assumption on L₂ (e.g. P≠NP). Full parity and full counting both remain unprovable in B₅, in spite of all its guarded grants. Hence no L⁺ nonproof result for TV⁰, nor containment in or independence at V⁰(2), VTC⁰, or PV₁ follows. The statement of proper inclusion into TV⁰ is unconditional and uses separate old-language computations, not L⁺.

## 1. Old-language counting arrays and exact caps

Let L_i denote repeated natural logarithms with any fixed eventual positive convention. Use Z35/E357's bounded graph h of bit length, D(t,v) of v=2^t, and b_j(n)=h iterated j times on n+2. For fixed θ=a/b>0 rational, j=4 or 5, define the pure guard

    n≥2, 1≤r≤n,
    ∃t,v≤n+2 [D(t,v) ∧ t^b≥b_j(n)^a ∧ h(r)v≤h(n+2)].

This is precisely the previous parity cap. C_{j,θ} asserts on every guarded n,r and X of length≤n the existence of the marked prefix-count array Y through r. Use one-hot rows indexed by 0≤i≤r with count position 0≤l≤r. Each row has exactly one count mark, row 0 marks 0, and the row i+1 count is that of row i plus X(i), where an absent bit is zero. Include explicit fixed polynomial marker/bounds/default fields. These are pure bounded-number checks after the string existential, and standard verification determines every designated row uniquely. This unary one-hot representation simplifies pure checking; output length is polynomial in the unary budget. The full count array principle (no extra cap except r≤n) is a theorem of TV⁰ by complete polynomial-size circuit evaluation, e.g. construct a fixed constant-size gate network for each bit of a bounded-width binary counter, then repack its rows into the marked representation by bounded comprehension. Equivalently, the standard counting-prefix axiom of VTC⁰ supplies it. Every guarded count grant follows by restriction and repacking. V⁰+C_{j,θ} also proves Q_{j,θ}, by comprehension of the parity of each marked number (oddness is a pure bounded arithmetic predicate); this does not establish the reverse implication.

As before, if θ₁<θ₂ for the same j, the same t,v witnesses and fixed-power monotonicity imply the θ₂ guard entails the θ₁ guard. Thus C_{j,θ₁} implies C_{j,θ₂} in V⁰ plus the axiom. This works without unrestricted exponentiation, for θ below or above 1, since b_j(n)≥1 and the denominator powers are fixed. We explicitly cumulate theories between j=4 and j=5, rather than assume standard asymptotic cross-j comparisons free of object-theory proof.

For standard n let R_{j,θ}(n) be the largest admissible r. Eventually t_min=ceil(b_j(n)^θ) and v=2^t_min fit the guard: t_min=o(ln n). The allowed bit length h(r) has maximum floor(h(n+2)/v), tending to infinity; the greatest r of that bit length realizes the cap and is ≤n. By b_j(n)=L_j(n)/ln2+O(1) we obtain

    ln R_{j,θ}(n) = Θ(U exp(−Θ(L_j(n)^θ))),  U=ln n,

where both upper and lower positive constants in the exponent may depend on j,θ. For the comparisons here this constant-factor-in-exponent form suffices, including θ>1 (where an O(1) additive approximation to b_j can incur more than O(1) in its θ-power). Explicitly there are c,C>0 with U exp(−C L_j^θ)≤ln R≤U exp(−c L_j^θ) eventually. This is only standard scale analysis, not an internally total cap function. The cap grows and its bound is stable under polynomially larger budget; the function U exp(−c L_j^θ) is eventually increasing in n. For the latter, differentiation gives logarithmic derivative 1/U−cθ L_j^(θ−1)dL_j/dU, whose second term is o(1/U) at j=4,5 with θ fixed. Thus padded smaller cases also fit after decreasing c and handling a finite exceptional set.

## 2. Mixed-gate fixed-depth hulls (key change from parity-only hierarchies)

For j=4, θ∈(0,1), or j=5, θ>1, define H_{j,θ} to consist of padded nonuniform functions with polynomial output length/magnitude and the following implementation for some fixed per-family a>0, c,c'>0, q>1 and ordinary constant depth d:

    size, including wires   ≤ exp(O(U L_4(u)^a)), U=ln(u+constant),
    arbitrary Boolean gates fan-in ≤ exp(U exp(−c L_j(u)^θ)),
    separate native XOR gates fan-in ≤ exp(U exp(−c' L_5(u)^q)),
    ordinary unbounded AND/OR and unary NOT also allowed.

An XOR gate is exactly the parity of its Boolean children, not an arbitrary gate at the larger parity cap. q is a fixed positive rational >1 for the given function; c,c',a and d may depend on the function. Zero- or one-input conventions and finite small budgets are hardwired. There is no uniform algorithm or polynomial-size claim about these named functions. Importantly the superpolynomial gate budget is not a superpolynomial *output* budget. Intermediate named function values have polynomial lengths and unary number magnitudes as in PI185.

Every fixed finite composition and fixed bounded-number truth/least-choice/comprehension construction stays in the same class. Under polynomial argument/number rescaling u↦u^C, U changes by fixed factors, L_4,L_5 change by o(1), so size bound preserves some fixed a (increase it if necessary), and gate constants c,c' can decrease by a fixed factor. For a finite set of subfunctions choose common maximum a, minimum c,c', and minimum q>1, still strictly above 1. Counts of polynomially many bounded-index parallel copies add a polynomial factor to size and a fixed depth for selection; fixed formulas have a fixed finite number of such layers and bounded quantifier domains polynomial in the output budgets. Composition sums fixed depths. These are precisely the semantic closure properties needed in the E316/PI185 compactness/term hull: expand the standard structure with the named functions and true universal formulas, form the generated hull in an elementary extension, take named bounded truth and least witnesses and comprehension arrays. This yields old V⁰ and pure bounded absoluteness in the hull. A proof of a pure checked witness grant in the realized old-language theory forces a finite candidate term list on all standard guarded inputs; verification and first-passing selection produces an actual named circuit for the designated unique bits. The proof never evaluates unbounded string quantifiers by circuits, nor requires polynomial circuit size for any named function. Output lengths and number magnitudes remain polynomial and all finite checks have fixed bounded syntax, which is what permits the polynomial domain expansion.

**Realizing the entire parity base.** All earlier proper B_α grants (fixed depth, stretched-log arbitrary fan-in) fit either arbitrary cap. All Q_{j',η} at j'≤4 from A₄ and every Q_{5,p}, p>1, fit the dedicated XOR cap: each supplied prefix bit is just the XOR of up to r input bits, within the fifth-log gate cap with q=p for a fifth-log grant, and e.g. q=2 for an earlier-log grant (L_{j'}^η≫L_5²). Hardwire all polynomially many padded cases and multiplex valid guard/length choices. This uses only constant-depth circuits and polynomial output. A given named function need not realize every grant simultaneously; each grant has its own function and parameters, and hull closure handles finite combinations. PI185's J_g is realized by explicit depth-two path expansion: for each prefix of length t≤g(W)=O(L_4(W)), the (i,j) product coordinate is OR over W^{t−1} internal paths of an AND of t edge entries. All prefix products across at most polynomially many cases and coordinates cost exp(O(U L_4(u))) gates and wires, which fits a=1 (or larger fixed a), without special arbitrary or XOR gates. Every L356 grant is a logical consequence of U+J_g, so also realized. Thus **every H_{j,θ} hull realizes A₅**, regardless of its arbitrary cap. This fixed-depth realization of J_g does not require any unproved polynomial-size constant-depth PMM circuit.

The same hull realizes C_{j,θ}: each designated one-hot count bit is a Boolean function of at most r≤R_{j,θ}(n) data bits, so one arbitrary gate suffices per output bit; polynomially many output bits and guarded case choices fit the arbitrary cap. More generally H_{5,p} realizes all C_{4,γ}, independently of γ, since L_4^γ≫L_5^p and latter allows the larger fan-in. Its hull therefore realizes T5_p; H_{4,γ} realizes T4_γ. The arbitrary gate descriptor itself is unconstrained in the nonuniform class, exactly as E316; this statement is not the assertion that full truth tables for arbitrary K-input functions have polynomial or exp(O(U L_4^a)) bit encodings. The restrictions count gates and incident wire sizes, not the length of their inaccessible truth tables.

## 3. PMM lower bound still applies to the mixed gates

For a supposed checked native L⁺ witness circuit in one H_{j,θ} class, use the unchanged L22/PI185 family with k=floor(log₂ W/2) and polynomial-size descriptor/serializer and verification. Hardwire/project as before to exact PMM. After polynomial budget changes and W² endpoint copies the size M is still exp(O(U L_4(W)^a)) for some fixed a, U=ln W. Depth D is fixed. For E349 use T=1+ln(M)/U, so 1+ln T=O(L_5(W)), H=C_*(1+lnT)λ^D=O(L_5(W)). Treat each dedicated parity gate as an arbitrary Boolean gate with its actual fan-in; the effective maximum K is bounded by the larger of the two displayed caps. For j=4, θ>0, L_4^θ≫L_5, and for j=5, θ>1, L_5^θ≫L_5. Also q>1 implies L_5^q≫L_5. Thus in either case

    H=o(ln U),
    ln(K+2) / (U exp(−H)) → 0,
    exp(H)=L_4(W)^{O(1)} < k.

These are exactly E349's simultaneous restriction sufficient conditions including the final survivor query height. Contradiction. The fixed per-family parity exponent >1 and fixed depth are essential; this is not allowing unrestricted XOR and does not use an invalid switching lemma for unbounded parity. Consequently L⁺ is unprovable in all realized theories T4_γ and T5_p, and by finite proof and nesting in their unions. The same applies to A₅ (already realized in every such hull). No truth assumption needed for this direction.

## 4. Counting separation via F₂, despite the larger parity gates

This is the new comparison: use the **field of two elements**, not the field-three parity argument. A dedicated XOR gate is represented *exactly by a linear polynomial*, regardless of its permitted fan-in. On true Boolean child vectors approximate each ordinary OR by 1−∏_{l≤t}(1−L_l), where L_l are independent random homogeneous F₂ linear forms. For a nonzero true child vector the chance all forms vanish is 2^(−t); for the zero vector the output is always exact. Approximate AND by complements, NOT exactly, and interpolate every arbitrary gate of at most K_A children by its exact multilinear polynomial of degree ≤K_A. Choose t=ceil(log₂(8M)) sufficient for union bound over every ordinary gate on its true child vector, then use induction along the actual circuit DAG: if no approximation fails on true child vectors, the resulting output is exact. Averaging fixes all coefficients to obtain a polynomial of uniform free-cube error ≤1/8. Its degree Δ obeys

    ln(Δ+2) ≤ O(D[ln(K_A+2)+ln ln(M+2)]),
    ln ln(M+2)=O(L_2(n)+L_5(n))

since M≤exp(O(U L_4^a)) after polynomial padding and D is fixed. It is only the *arbitrary* fan-in K_A that appears. The larger dedicated parity fan-in drops out of the degree bound.

For a purported C_{j',θ'} proof in one realized theory, finite candidate checking gives the exact count array. At standard n fix r=m=R_{j',θ'}(n) and take m independent free bits (zero remaining positions; if exact encoded string length is required, pad by a marker outside the free prefix). The final count comparison `count>floor(m/2)` is a pure bounded test on the one-hot row, yielding strict majority by O(1) ordinary layers and polynomial output changes. We recall the elementary PI36 F₂ annihilator obstruction: if Δ=o(sqrt m), choose a nonzero multilinear F of degree ≤h=floor(m/2)−Δ−1 vanishing on the error set of the approximant P. This is possible because ∑_{i≤h}binom(m,i)=(1/2−o(1))2^m exceeds (1/8)2^m. On the lower half of the cube FP vanishes (either P is correct and zero or F is zero); its degree is ≤h+Δ<floor(m/2), so triangular evaluation on subsets of size ≤floor(m/2) forces the product identically zero. On the upper half either P=1 and hence F=0, or its error implies F=0. Complementing all inputs of F preserves degree and vanishes on all weights≤h, so the same triangular argument forces F=0, contradiction. This verifies the needed majority lower bound without importing a new modular lower bound.

The arbitrary cap gives ln(Δ+2)≤O(U exp(−c L_j^θ)+L_2+L_5); dividing by ln m yields a ratio tending to zero whenever:

* j'=j and θ'<θ, because L_j^θ dominates L_j^θ', or
* j=4,j'=5 with any θ∈(0,1), θ'>1, since L_4^θ≫L_5^θ'.

In either case Δ=m^{o(1)}=o(sqrt m), contradiction. Here constants are fixed per extracted family, and the cap lower bound in §1 is used with its own possibly larger constant C. This is an actual separation in the presence of all prior guarded parity principles, not the earlier observation that a larger parity cap excludes counting by projecting parity.

## 5. Deducing the strict ladder, unions, and upper cut

For any fixed γ choose γ' with γ<γ'<1. H_{4,γ'} realizes A₅ but omits C_{4,γ} by §4. Therefore A₅⊊T4_γ. For γ₁<γ₂, same-guard implication gives T4_γ₂⊆T4_γ₁; the H_{4,γ₂} hull realizes the smaller theory but excludes C_{4,γ₁}, proving strictness. Each T4_γ is strictly below its union B₄ by choosing a smaller rational exponent. If B₄ proved C_{5,p}, the finite proof would lie in a single T4_γ, using monotonicity and that A₅ is a common base; H_{4,γ} excludes it by the cross-j comparison in §4. Consequently B₄⊊T5_p for every p>1.

For p₁<p₂, the H_{5,p₂} hull realizes T5_p₂ (including all fourth-log count grants) but excludes C_{5,p₁}. Same-guard implication gives strict T5_p₂⊊T5_p₁. Each T5_p is strictly below B₅ by choosing 1<p'<p. Every finite proof from B₅ lies in one T5_p, so their L⁺ nonproofs persist at the union. All these are old-language theories; the explicit cumulative definition avoids assuming nonstandard cross-j implications.

For full count, use m=n free bits (or n−1 with a fixed marker and one adjusted threshold). In every H_{j,θ}, the preceding F₂ degree bound is o(ln n), yielding Δ=n^{o(1)} and the same strict-majority contradiction. Thus full count is not provable in B₅ by finite proof containment. It is a TV⁰ theorem as in §1, showing the final upper proper inclusion. In addition, treating the dedicated XOR gates as arbitrary gives effective ln K=o(U); apply the ordinary F₃ approximation of E349/PI36 at fixed depth and the same size bound, so Δ=n^{o(1)} excludes full parity itself. Both exclusions hold at finite-proof unions. They establish proper theory strengthening toward threshold computation without claiming VTC⁰ containment of the entire A₅ base or arbitrary full counting within it.

## 6. Comparison to previous tiers and limits

Even without the fifth-log parity strictness theorem, every assertion above follows for the explicitly defined A₅, because its axioms are realized directly in the mixed-gate hull and are all TV⁰ theorems. E365 can independently establish how the fifth-log parity tiers sit below A₅. The key additional mechanism of this result is unequal treatment of bounded XOR and arbitrary gates in the two lower bounds: E349 sees both fan-ins but controls their fixed margin; F₂ approximation sees only the arbitrary fan-in, so parity grants already covering larger prefixes do not imply the new count grants. This produces real additional old-language strength at familiar numerical cap scales. The mechanism does not work simply by letting parity gates be unbounded (the PMM margin would fail), nor does it resolve majority at unrestricted gate fan-in, uniform polynomial-size computation, or extraction from full bounded-arithmetic systems. All proofs external; no Lean formalization of the new switching application claimed.

## 7. Stronger final version: lift *every* E365 parity profile to counting above its entire B_ω union

E365's completed profile theorem gives more than A₅. Write P∞=its B_ω (the union of all finite-log and supplied-log-star parity tiers). The entire two-tier count conclusion above can be strengthened by replacing A₅ with P∞, and then repeating every E365 tier at counting strength. Here the E365 definitions are used precisely: F_p=b_5^p (p>1), F_{i,δ}=b_5 b_i^δ (i≥6, δ>0), and G_{d,δ}=b_5 [h^d(H(n+2))]^δ (d≥0, δ>0). E365 proves these positive eventual profiles satisfy L_5=o(F), F=o(L_2) and its polynomial-padding stability test. For each such F, use *its exact same pure guard*, including the extra supplied chain for G, but replace the output by the prefix-count array of §1. Denote this C_F. The same application also allows the earlier Q4γ guard C_{4,γ} with profile L_4^γ, which meets the same two size/margin conditions and fixed-log padding.

**Generalized mixed hull.** In H_{j,θ}, replace the arbitrary-gate cap by exp(U exp(−c F(u))) for the fixed target arbitrary profile F, and the dedicated-parity cap by exp(U exp(−c' G(u))) for *any one fixed per-family profile G in the full E365 sequence* (not necessarily a fifth-log pure power). Retain size exp(O(U L_4^a)), fixed depth and polynomial output. Denote this class H_F. Within each finite composition the finitely many selected parity profiles are ordered by their eventual asymptotic scale (including equivalence of the exact same profile), by E365's comparisons; choose the asymptotically smallest profile, absorbing fixed constants by decreasing c'. The selected profile is again fixed, satisfies L_5=o(G), and is allowed in the definition. Uniform padded length cases need the E365 high/low split because profiles may have integer-height jumps: for ln(n+2)≥sqrt(ln u), E365 gives G(n)≥d_C G(u) at every n≤u^C (and likewise F); for the low range ln K≤ln(n+2)+O(1)≤sqrt(ln u)+O(1)≪U exp(−c'G(u)), by G=o(L_2). The same size/depth and pure checking closure applies as before. No assumption that a log-star profile is smoothly increasing at all integer budgets.

The hull realizes *each* constituent parity axiom of P∞ by its own dedicated XOR gates with the corresponding G (earlier E357 grants use any suitable fifth-log profile), selecting guarded cases including the supplied chain by pure bounded checks. Different named functions can use different G, and every finite composition still has one permitted G after the minimum adjustment. For every standard n the supplied chain has polynomial size and can be fixed in a lower-bound extraction; no theory has to provide a chain witness. J_g still uses the depth-two path expansion and all prior base functions fit. Thus every H_F realizes the entire P∞, not merely A₅. It also realizes C_F and any previously cumulated counting grant with profile F_old dominating F; their resource bounds follow from E365's same guard cap and its padding analysis. The E349 PMM recurrence still has H=O(L_5). Treating both gate types as arbitrary gives ln(K+2)/(U exp(−H))→0 since both F/L_5 and G/L_5→∞ for the actual fixed family parameters. The terminal condition remains exp(H)<k. Therefore bare L⁺ is unprovable in the H_F hull, despite its realizing the *whole* parity union.

In the F₂ approximation the dedicated XOR gates are exact degree one regardless of G, so for target C_{F'} with F'/F→0 we get

    ln(Δ+2) / ln R_{F'}(n)
        ≤ O(exp(−c F(n)+C F'(n))) + o(1) → 0.

The o(1) size term follows from ln ln M=O(L_2+L_5) and F'=o(L_2). The same strict-majority argument excludes C_{F'}. This also handles extra supplied chain inputs by hardwiring the valid standard chain and keeping the budget polynomial. For all same-base rational guards the earlier E365 fixed-power monotonic implications transfer verbatim to counts (same t,v and chain); different bases are explicitly accumulated. Full count omission follows by m=n; full parity omission follows by treating both capped gate types as arbitrary in F₃. All grants remain TV⁰ theorems by full count and bounded repacking.

To state the resulting order without collisions with E365's notation, define recursively:

    D4_γ = P∞ + C_{4,γ},       D4 = ⋃_{0<γ<1} D4_γ,
    D5_p = D4 + C_{F_p},       D5 = ⋃_{p>1} D5_p,
    Dj_δ = D_(j−1) + C_{F_{j,δ}}, Dj = ⋃_{δ>0} Dj_δ (j≥6),
    Dω = ⋃_{j≥5} Dj;
    Ed_δ = E_(d−1) + C_{G_{d,δ}}, Ed = ⋃_{δ>0} Ed_δ (d≥0),
    E_(-1)=Dω, Eω=⋃_{d≥0} Ed.

All parameters rational in the given ranges, all unions finite-proof. The comparisons are now

    P∞ ⊊ D4_γ ⊊ D4 ⊊ D5_p ⊊ D5 ⊊ D6_δ ⊊ D6 ⊊ D7_δ' ⊊ D7 ⊊ …
       ⊊ Dω ⊊ E0_δ ⊊ E0 ⊊ E1_δ' ⊊ E1 ⊊ … ⊊ Eω ⊊ TV⁰.

Each indexed tier is a strict dense rational chain in reverse exponent order. For the initial count extension P∞⊊D4_γ, choose any larger exponent γ'<1 in the arbitrary-gate part of H_F. That class still realizes every parity grant of P∞ but excludes C_{4,γ}. At successive tiers each finite proof from the preceding union lies in one earlier count stage (or P∞ as just handled), whose profile asymptotically dominates the new profile by E365. Cross-tier strictness follows from the F₂ exclusion, and same-tier strictness from the combination of pure guard implication and F₂ exclusion. Each stage is properly below its own union by choosing a smaller allowed exponent. A finite proof from Eω lies in a single earlier stage, so neither bare L⁺ (PMM), full count (F₂) nor full parity (F₃) can be proved there. TV⁰ contains every used axiom, hence Eω⊊TV⁰. This is genuinely an additional entire sequence of dense **counting** tiers *above* the completed E365 parity union, not merely reindexing E365. It also yields countably many additional old-language computations beyond the first two counting tiers of §§1–6. No characterization of a cofinal hierarchy is claimed, no full-count or full-parity endpoint has been reached, and the fixed polynomial-output and per-family unbounded-multiplier constraints are essential.

## 8. Comparison to PI188's separate matching-product branch

The H_F recurrence has H=O(L_5), not just o(L_2). On the hardwired J_s^5 guard of PI188, k_s(W)=exp(Θ(L_5(W)^s)), s>1, so exp(H)<k_s(W) eventually. The same E349 PMM extraction with this smaller endpoint depth applies (k_s≤ln W eventually), independently of whether the old-language theory has any count grants. Thus every H_F hull omits every J_s^5, and Eω omits each by finite-proof containment. Conversely Eω contains all fifth-log parity grants, including P_{p'}^5 for any 1<p'<p. PI188's two- and three-coordinate grid stages T_{s,p} and V_{s,p,q} omit those guards by their F₃ proof. Hence the final count union here is **incomparable** with each of those grid stages. Neither branch contains the other; no conclusion about L⁺ or full parity in their arbitrary joint theory follows.
