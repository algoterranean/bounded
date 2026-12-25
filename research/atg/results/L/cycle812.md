# L812 — The rational trace profile is not a classification: a strict dense ladder in one fiber

Dependencies: Z297 (the unchanged fixed interpreter and real command schedule), [E316](../E/cycle316.md), [revised PMM manuscript](../../manuscripts/PMM_Trace_Independence_Rev806.tex), [L799](cycle799.md), [L810](cycle810.md). Write T*=⋃_{0≤α<1, α rational} T_α as a deductive theory in the original unaugmented old language. This is one explicit refinement, not a claim of density/classification of the full theory interval.

## 1. Exact new grants and their budget

Use the same original B interpreter, genuine tautological block words of x blocks (raw length 24x), and requested actual prefix through update 1+24r. Let h denote the original bounded bit-length graph, with h(0)=0. For a fixed positive rational β=p/d define a different guard

    G^(β)(r,x): x≥1, r≤x, h(r)^d · h(h(x))^p ≤ h(x)^d,

and let B^(β) be exactly B's prefix grant under this guard. There is no change to the machine, checker, block encoding, or physical execution. Define

    R_β = T* + B^(β)       (β∈Q, β>0).

All these theories are recursively enumerable axiomatizable: T* is the effective union of the original rational grants over V⁰ and the new guard is one fixed bounded-number formula. Every R_β is a subtheory of TV⁰, since TV⁰ can supply the actual prefix at any already supplied r≤x using bounded bit recursion; the truth of the guard is not needed to construct that prefix.

Externally, write m=h(x), b=h(m). For fixed β>0, as x→∞, M=floor(m/b^β) grows without bound and eventually is less than m. The standard maximal permitted r is

    r_max(x,β)=min{x,2^M−1}
              =exp(Θ(log x/(loglog x)^β)).

This is subpower in x but eventually exceeds exp(C(log x)^α) for every fixed C>0 and α<1. Each actual interpreter prefix reads at most 24r raw bits, through update 1+24r; the complete tableau itself has the old polynomial packing bound and is not restricted to this many bits.

## 2. Guard inclusions are actual bounded arithmetic

For β1=p1/d1<β2=p2/d2 let x≥1, b=h(h(x))≥1, m=h(x). Raising the β2 inequality to the fixed power d1 gives

    h(r)^(d1d2) b^(p2d1) ≤ m^(d1d2).

Since p1d2<p2d1 and b≥1, replacing exponent p2d1 by p1d2 preserves the inequality. Thus

    (h(r)^d1 b^p1)^d2 ≤ (m^d1)^d2.

Fixed positive powers are order-reflecting on nonnegative numbers, a fixed finite multiplication/order derivation in V⁰. It follows that G^(β2) implies G^(β1), including r=0. Thus B^(β1) proves B^(β2) over V⁰ by the guard implication, and R_β2⊆R_β1. Larger β means less available read time. This is not the old rational α order.

## 3. Witnessing hull at each new scale

For a fixed β>0 use the external nonuniform class D_β of polynomial-size, fixed-depth, polynomial-output circuits with unbounded AND/OR/NOT and arbitrary Boolean gates of fan-in bounded by

    exp(C log(u+2)/(loglog(u+3))^β)

for some positive constant C depending on the family; u is the original unary-number/string-length budget. Bounded small u can be absorbed in C. This scale is subpower. The same term-hull argument as E316 applies, with the following explicit verifications:

- Under polynomial substitution of the input budget, log(u+2) changes by at most a constant factor. The positive function L/(log L)^β is eventually increasing (its derivative has the sign of 1−β/log L), so taking a maximum over polynomially bounded intermediate budgets preserves the scale up to a constant. Fixed compositions remain polynomial-size fixed-depth with polynomially bounded outputs. The ordinary bounded-number formula checking, least bounded-number witness functions, comprehension and absoluteness are unchanged.
- The actual B^(β) prefix has ≤24r active raw bit accesses, with r≤r_max(x,β). At fixed input sizes and time each dynamic trace bit is a Boolean function of at most this many raw bits, so one permitted arbitrary local gate per dynamic coordinate suffices; static fields are fixed/copied and the exact polynomial packing is the old one. Nonuniform length/time selection and pure guard checks use polynomially many constant-depth gates. Thus the canonical prefix-witness function, returning a dummy when the guard fails, belongs to D_β.
- For each original fixed rational α<1, the B_α prefix reads only exp(O((log u)^α)) bits. This is bounded by exp(O(log u/(loglog u)^β)) because (log u)^(1−α)/(loglog u)^β→∞. The same coordinate argument realizes B_α in the D_β hull.

Consequently a term hull of an elementary extension of standard arithmetic expanded by all named D_β functions satisfies R_β, with the same bounded-number absoluteness. If R_β proves a genuine ∀ parameters ∃ trace axiom with pure bounded matrix, a finite term cover and parallel first-passing selection yield a D_β witness family, exactly as in Lemma 5.1 of Rev806. No efficient uniform construction of the arbitrary gate truth tables is assumed.

## 4. Concrete parity reduction using B itself

We give an external reduction for strictness rather than asserting an unproved internal padding/simulation theorem for the new guards. Hypothetical provability of a B-prefix grant implies a witness circuit producing its actual trace, so that circuit may be tested on an explicit family of command streams.

On s independent Boolean bits, construct a layered dual-rail monotone circuit computing parity and its complement: maintain two rails of each gate and represent XOR by (a∧¬b)∨(¬a∧b), its complement by (a∧b)∨(¬a∧¬b), using the positive/negative rails. These are monotone AND/OR operations on rails. Initial rails are the bits and their complements, and layer alignment uses copy gates. For example a sequential XOR fold with copied input rails has polynomial width and depth, hence the dense-layer command schedule of the original B interpreter has at most C₀(s+1)^K blocks for fixed constants C₀,K. The exact old schedule uses Load, BackS, Begin, Read, Put, BackD, Swap and stores the final parity rail in a known source-tape cell at its actual command checkpoint. The 96-step command format and four tautological blocks per command are unchanged. Input opcode bits are constants, input bits, or their complements; no computation of parity is hidden in the encoding. Mapping independent bits to the marked padded tautology input is therefore ordinary constant-depth polynomial size.

For a grant G^(β1), let m=h(x), b=h(m), M=floor(m/b^β1). Choose

    s=floor(2^(M/(2K))).

For sufficiently large x, the command stream has at most C₀(s+1)^K≤2^M−1 guarded blocks. Use its actual block count r, pad the remaining x−r blocks of the host tautology word, and request the exact prefix through 1+24r, containing the final known parity checkpoint. All externally chosen sizes, command positions and the inspected trace coordinate are constants for that x; only the s data bits vary. The total argument budget is O(x), since r≤x and the raw word/mark and its supplied assignment have the old sizes. Reading the indicated tape-cell bit from any genuine supplied trace yields parity of these s independent input bits. We have

    s=exp(Θ(log x/(loglog x)^β1)).

This use requires no proof inside V⁰ that B^(β1) simulates arbitrary programs or that its guard is polynomially paddable. It uses B's actual finite standard command semantics from Z297 and a hypothetical witness family for the exact grant.

## 5. Strict dense ladder in one original trace-profile fiber

Fix 0<β1<β2. Suppose R_β2⊢B^(β1). The D_β2 hull yields a witness family which, under §4's external data map, gives fixed-depth polynomial-in-x circuits computing parity on s=exp(Θ(log x/(loglog x)^β1)) bits with arbitrary-gate fan-in ≤exp(O(log x/(loglog x)^β2)).

Use the manuscript's F3 parity argument: approximate each unbounded AND/OR by degree O(log x) with per-gate error inverse-polynomial in x, use exact degree at most the local fan-in for additional gates, compose through the fixed depth, and average. The resulting polynomial agrees with parity on at least 7/8 of inputs and has degree

    Δ ≤ (exp(O(log x/(loglog x)^β2)) + O(log x))^O(1)
      = exp(O(log x/(loglog x)^β2))
      = o(sqrt(s)),

because β2>β1. The sign-cube vanishing-polynomial dimension argument of Rev806 Lemma 6.4 excludes such an approximation. Thus R_β2 does not prove B^(β1), and

    R_β2 ⊊ R_β1  whenever 0<β1<β2.

Also T*⊊R_β for every β>0: a T* proof of the new grant lies in some fixed proper T_α by finiteness, and its C_α hull has fan-in exp(O((log x)^α)), which by the same parity reduction and degree argument is too small for s at the new scale. The endpoint strictness R_β⊊TV⁰ follows because the common C_<1 hull realizes R_β (or by first using its D_β hull) but cannot supply B_1: apply §4's actual parity-command construction with guard r=x and s polynomially large in x; a hypothetical subpower witness family gives degree x^o(1)=o(sqrt(s)), impossible. TV⁰ actually proves B_1.

Therefore the rational positive β indices, in reverse order, give a countably infinite dense ladder of distinct **effective** theories strictly between the original proper union T* and TV⁰. Density holds between any two R_β stages by choosing an intermediate rational β. Every one of these theories proves every original proper B_α and omits B_1: all have the identical original rational trace-grant profile, despite being strictly different. The original dense chain cannot classify all intermediate theories. This is a particular same-profile family, not a general classification or density theorem for all deductively closed theories between V⁰ and TV⁰.

E316's common subpower hull realizes all these R_β and omits L⁺, giving unconditional fixed-quadratic positive-trace nonproof at each stage. Indeed it also realizes the whole new scheme of grants if ever needed; no additional order claim for that scheme is being made here. Assuming standard truth under P≠NP, each R_β has conditional L⁺ independence. The precise ordinary verified-acceptance negatives of PI218/L660 likewise inherit nonproof from their TV⁰ endpoint theorem. None of this proves conventional total-correct decision nonproof or quadratic endpoint nonproof.

## 6. Complete classification of this single profile, not of theories

For any deductively closed T with V⁰⊆T⊆TV⁰ in the same language, define

    P(T)={q∈Q∩(0,1] : T⊢B_q},
    θ(T)=sup(P(T)∪{0}).

By original guard inclusions, P(T) is downward closed in the positive rational index set. If q<θ(T) then there is p∈P(T) with q<p, hence q∈P(T). If q>θ(T), q∉P(T). Thus:

- If θ=0 then no positive rational grant is proved.
- If θ is irrational, P(T) is the strict positive rational lower cut of θ.
- If θ is positive rational (including 1), the profile is either the open lower cut or that cut with the boundary grant B_θ included.
- At θ=1 the closed profile forces T=TV⁰ because B_1 suffices for that endpoint. The open profile at 1 is shared by T*, all R_β, and potentially other intermediate theories.

Every such abstract profile is realized: at open θ<1 use the raw real cut C_θ of L810; at open θ=1 use T* (not the redefined C_1 endpoint); at rational closed θ>0 use T_θ. For θ=0 use V⁰. Irrational boundaries have no distinct closed rational profile.

If T is recursively enumerable axiomatizable, its set of proved B_q is c.e. by effective theorem enumeration. The strict lower cut of θ among proper rationals is the set of p for which some enumerated q∈P(T) has p<q. This is c.e., hence θ is left-c.e. Conversely every left-c.e. θ is realized by its effective open raw-cut theory (including raw union at 1); a rational closed profile is realized by T_θ. This classifies the possible thresholds/boundary statuses for effective theories, not their axioms, consistency strength, completeness, or other theorems.

**Interpretation.** Dense means between any two chosen distinct stages there is another chosen stage; exhaustive classification would require every intermediate theory to lie in the chosen family. Even the most natural one-dimensional trace-strength map is many-to-one, as the R_β ladder demonstrates using the same native interpreter and genuine subpower schedules. This is an explicit mathematical answer to why density is not coverage, not a request to manufacture further unrelated hierarchies.
