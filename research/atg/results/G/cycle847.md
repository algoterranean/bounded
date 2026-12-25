# G847 — Natural prime-specific lower halves: full dense chains from V^0 to TV^0

This supplement answers the user's possible stronger reading of "how many chains?" G845's prime-specific companion chains start at M_p, not V^0. We can fill the interval below M_p as well by the direct natural modular scan version of PI-36. The whole chains share both V^0 and TV^0, though only their upper proper portions are pairwise incomparable at *every* cross-prime pair. Cross lower/upper stages have precise inclusions instead. No arbitrary maximality or new complexity separation.

## 1. Actual modular scan axioms

For a fixed modulus m≥2, let P_m be a fixed native finite-state machine: on each genuine 24-bit tautology block whose sixth bit is data, advance input one step per update and update the m residue flag by that bit mod m, with all 36 actual scan rows legal, unchanged work tapes and a legal halt at the true right sentinel. Use L830/G837's actual raw framing and elapsed prefix 1+24r. Input X has x data bits (absent bits zero) plus fixed framing; choose r≤x satisfying Z297's G_a(r,x). Let H_{m,a} be the old-language guarded prefix existence axiom for P_m.

For a=1, H_{m,1} is equivalent over V^0 to the natural Cook–Nguyen MOD_m full prefix-array axiom. From a supplied history with r=x, extract the 0-through-x residues by bounded comprehension at actual block checkpoints. Conversely a supplied natural residue array determines every live state's residue and phase at each actual update by the fixed block boundaries; the input head, work tapes, and static table fields are filled by bounded comprehension, with the residue update checked by the array axiom. This builds a genuine trace through 1+24x, then truncates to any r≤x without requiring new recursion. All raw block construction and checker fields use the exact prior convention. For a<1 the same argument grants H_{m,a} from MOD_m.

For fixed prime p define A_{p,0}=V^0, and for 0<a≤1 rationals let
    A_{p,a}=V^0+{H_{p^e,a}: e≥1 standard}.
Then A_{p,1}=M_p as defined in G845 (countable union of the natural full prime-power axioms). A stage introduces the actual fixed modular prefix computation scheme for a single characteristic, not arbitrary guarded halting or all computation.

## 2. Strict dense lower half

For rational 0≤a<b≤1, A_{p,a}⊂A_{p,b} strictly. Monotonicity follows from the guard inequalities and truncation. To witness noncontainment choose q≠p prime (p arbitrary). Use the PI-36 hull whose allowed arbitrary gates have fan-in exp(O((log u)^a)), no unbounded MOD gates; at a=0 use ordinary bounded-depth AND/OR/NOT only. It supplies every H_{p^e,a} because each fixed machine's trace coordinate depends on at most the first r guarded bits, and output budget is polynomial in the host. This holds for all fixed e simultaneously by a countable selected named language; each finite term contains only finitely many of them. It cannot compute the H_{p,b} residue: choose s=exp(Theta((log x)^b)) independent input bits in host x. Full H_{p,b} would produce MOD_p on s bits after genuine supplied trace projection. Finite term witness extraction and supplied checker selection (as in PI-36/G845) would imply a circuit of host size polynomial x and fixed depth with fan-in exp(O((log x)^a)), whose F_q approximate degree is o(sqrt(s)); contradiction to Smolensky's distinct-prime residue bound (use vector residues by projection or shift copies, sufficiently small error). For b=1 choose r=x, direct full scan. Thus every lower proper stage strict below M_p, and even their proper union cannot prove full MOD_p by finite support of proofs.

Concatenate the lower family A_{p,a}, 0≤a≤1, with G845's upper family J_{p,b}=M_p+B_b, 0≤b≤1. They meet at A_{p,1}=M_p=J_{p,0}. All stages before M_p are strictly below it and all after strictly above; density inside each half extends across M_p (if endpoints straddle M_p, M_p itself is intermediate, or interpolate on either nontrivial half). Reindex on rational [0,1] by a=2t for t≤1/2, b=2t−1 for t≥1/2. This yields one strict dense countable chain C_{p,t} sharing both endpoints V^0 and TV^0, for every prime p. Different primes give distinct full chains (different incomparable middle anchors M_p). They share the extremes but not their modular anchors.

## 3. Cross-placement, with actual lower/upper relations

For any distinct primes p,q and every positive lower a,b≤1, A_{p,a} and A_{q,b} are incomparable. Indeed A_{p,a}⊆M_p; even M_p omits H_{q,b} by precisely the padded MOD_q separation from G845 §2, using host size x, s=exp(Theta((log x)^b)), and constant-depth MOD_p poly-size circuits. Reverse similarly. For every proper upper index a<1, J_{p,a} and J_{q,b} for b<1 remain incomparable by G845 (full opposite mod omitted in each). But it would be false to infer that *all* proper cross-stage pairs in the concatenated chains are incomparable: a low prefix-only stage can be contained in a higher other-characteristic full interpreter stage.

Precisely, for 0<a≤1, 0<b<1, p≠q,
    A_{p,a} ⊆ J_{q,b} iff a≤b.
Strict when it holds, and J_{q,b} is never contained in A_{p,a}. Forward: Z297 B_b internally proves every separately fixed P_m,b; guard monotonicity yields H_{m,a} for a≤b. Reverse if a>b: named q-modular + arbitrary-gate b-scale hull of J_{q,b} omits H_{p,a}, by lower bound over F_q. And A_{p,a}⊆M_p cannot prove full MOD_q, so reverse inclusion is impossible. For b=0 (J_{q,0}=M_q), positive a is never contained, same base-class proof. For p=q, A_{p,a}⊆M_p⊆J_{p,b}, with strictness except the common anchor (a=1,b=0). At b=1 TV^0 contains the full chains.

Likewise for original T_b, 0<b<1,
    A_{p,a} ⊆ T_b iff a≤b;
    T_b is never contained in A_{p,a} for a>0.
Use Z297 for inclusion; pure b-scale arbitrary gate hull with approximation over q≠p for failure when a>b. T_b is not contained in M_p by G845, hence cannot be contained in its subtheories. Thus the actual natural lower halves interleave with the original chain by the same exponent resource order, without collapsing different primes.

## 4. Transfer of proven nonproofs and scope

Each A_{p,a} is contained in M_p, and each proper J_{p,b} in M_p+all separate subpower grants, so the L838/G837 unconditional clock-free total-SAT-decision independence (and positive clocked nonprovability for actual terminal correctness) applies on every proper stage of every full prime-specific dense chain. For the proper lower A_{p,a}, a<1, Z297 also embeds it into T_a; hence the independently proved E316 bare positive fixed-degree lower nonproof and L828 exact bridge independence descend there. At the M_p anchor and the proper upper modular half, the bare E316 nonproof is not asserted; G837/L838 applies to actual total decision only. No conclusion at TV^0, VTC^0, or PV1 from this embedding.

This is countably many explicitly natural full dense chains, not merely countably many distinct samples or a construction of maximal chains. Continuum many arbitrary dense subchains exist as in G845; no full theory interval classification. No main P≠NP-only conventional negative nonproof.
