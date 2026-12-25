# PI-187 · Orbitwise quantitative hardness and information cost of checked witnesses

Cycle 362. Builds on [PI-186](orbit_witness354.md), [E349](../results/E/cycle349.md), [L325](../results/L/cycle325.md), and [L22](../results/L/cycle22.md). This is a quantitative obstruction to auxiliary information in candidate-witness circuits, not a claim about arbitrary polynomial-time or unrestricted parity/threshold extractors.

## 1. A uniform orbitwise bound at near-power fan-in and growing depth

Use exactly the PI-186 native hard family E(M), full k-tuples of W-permutations, k=floor(log_2 W/2), the marked positive failing pair and actual trace, and the two transitive endpoint orbits Ω_b. Let U=ln W, V=ln U. Fix 0<γ<β<1 and c>0. Suppose C_W is a candidate circuit of polynomial size, polynomial output budget, depth o(ln V), ordinary AND/OR/NOT and arbitrary gates of fan-in at most

    K <= exp(U exp(-c V^β)).

For each b separately and sufficiently large W,

    Pr_{M uniform in Ω_b, random tape R}[C_W(E(M),R) verifies] < exp(-U exp(V^γ)) = ε_W.       (1)

The random tape can have any fixed polynomial bit budget and is independent of the input. The bound holds uniformly over all hardwired auxiliary constants of polynomial total length in circuits with the same specified size/depth/fan-in bounds (not merely for one fixed sequence).

Proof. If success is at least ε_W for arbitrarily large W, fix a random tape by averaging. The group action in PI-186 preserves the endpoint bit, is transitive on Ω_b, and is literal input rewiring. A list of at most

    T_cover = ceil((k W ln(W+2)+2)/ε_W)

relabelings suffices to cover every element of the chosen orbit by a passing candidate. On the opposite orbit, no verified candidate has the chosen endpoint bit. OR the verified chosen-endpoint flags over the list (or complement for b=0) to get an exact PMM circuit. The original candidate, serialization, verification and projection all have polynomial cost per copy. W² endpoint copies add only a further polynomial factor. Including sizes of wires and all ordinary operations, the enlarged total number M of gates is bounded by exp(O(U exp(V^γ))). The depth D is the original o(ln V) plus a fixed constant, hence D=o(ln V), and the ordinary gate additions do not enlarge K. Polynomial descriptor/input-budget rescaling can decrease c to a fixed positive constant, as in E349.

Set T=1+ln(M)/U in E349 (distinct from T_cover). Then 1+ln T=O(V^γ), and its coupled recurrence bound is H=C_*(1+ln T)λ^D=O(V^γ) V^{o(1)}=V^{γ+o(1)}. Consequently H=o(V), exp(H)<k since ln k=V+O(1), and

    ln(K+2)/(U exp(-H)) = O(exp(H-c V^β)) -> 0.

All three E349 sufficient conditions hold, including its terminal query-height test. Contradiction. If there were any choices of polynomially long auxiliary constants and tapes violating the bound at arbitrarily large W, pick one such choice nonuniformly for each violating width; the same exact circuit contradiction applies. This proves the uniform form of (1). The proof does not require the relabeling list to be constructed uniformly.

In particular, for the PI-185 fixed stretched-log scale ln K=O(U^α), α<1, the above conclusion holds for EVERY fixed γ∈(0,1) by choosing γ<β<1 and applying the larger E349 gate class. L325 already forbids certain superlog cut budgets at fixed depth; the strengthened scale here allows slowly growing ordinary depth, near-power arbitrary gate fan-in, and a distributional bound on either orbit separately.

### Parameterized version

Let a polynomial-size decoder with polynomial output have depth bound d(W), arbitrary fan-in bound K(W), and let B(W)≥U. Repeating the same amplification at ε_W=exp(−B(W)) produces total gate count M with ln M=O(B(W)+U). Thus a sufficient general quantitative hypothesis is

    H_B = C (1+ln(1+B(W)/U)) λ^{d(W)+C_0} = o(ln U),
    ln(K(W)+2) = o(U exp(−H_B)),

where C_0 bounds the ordinary serializer/check/projection depths and C is a sufficiently large absolute constant after accounting for fixed polynomial size exponents. The first hypothesis implies exp(H_B)<k at the present k=floor(log_2 W/2). Under these two hypotheses, (1)–(2) and the advice-count bound hold with exp(−B(W)) in place of ε_W. This gives an explicit tradeoff applicable to tighter near-power fan-in scales if their decoder depth retains the corresponding margin; no claim that arbitrary subpower fan-in at arbitrary slowly growing depth meets it.

## 2. Auxiliary information, not just auxiliary bit count

Fix a width/orbit and such an ordinary candidate decoder C_W(E(M),A,R), with A a polynomial-length auxiliary string supplied by an otherwise computationally unrestricted helper; allow the helper to depend arbitrarily on M and on the decoder's random tape R. R is independent of M. The decoder circuit receives both strings as ordinary inputs. Let P denote the actual joint finite distribution of (M,R,A), with M uniform in Ω_b. Let V be the event that the supplied native candidate passes the exact L⁺ bounded verification (which does not assume correctness of the help). Write δ=P(V).

Then with binary logarithms,

    I_P(M;A | R) >= δ log_2(1/ε_W) - h_2(δ).        (2)

Here I is ordinary conditional mutual information and h_2 binary entropy. This is stronger than merely counting the possible auxiliary bit strings: it measures actual information carried by the helper about the input, after free randomness has been accounted for. The helper may be randomized, adaptive, and perform arbitrary computations; the claim only restricts the ordinary decoder and the length/encoding of the auxiliary transcript. For interactive schemes, A can be the complete encoded received transcript if the entire candidate-decoding computation with transcript and tape as inputs satisfies the above size, depth and fan-in bounds. No claim that general proof witnesses have such a decoder.

Proof. Define Q by keeping the distribution of (M,R), but draw A from P(A|R), independently of M conditional on R. Under Q, fixing each R=r and A=a with positive probability leaves M uniform on the same orbit. The circuit obtained by hardwiring these constants obeys the uniform form of (1). Hence q=Q(V)≤ε_W. If δ>0 then q>0, since P is absolutely continuous with respect to Q (every P-positive tuple has P(M|R)>0 and P(A|R)>0). By definition of conditional mutual information,

    D_2(P || Q) = sum P(m,r,a) log_2( P(a|m,r) / P(a|r) ) = I_P(M;A|R).

Coarse graining to V and its complement (the log-sum inequality, applied twice) gives

    I_P(M;A|R) >= δ log_2(δ/q) + (1-δ)log_2((1-δ)/(1-q))
                >= δ log_2(1/q) - h_2(δ)
                >= δ log_2(1/ε_W) - h_2(δ).

Use the usual zero-probability conventions; when δ=0 the bound is trivial. No independence of helper and tape under P is presumed. This proof also works when no tape is provided.

## 3. Consequences and scope

For constant δ>0, (2) forces conditional mutual information Ω(U exp(V^γ)) bits between the helper and the native table parameter on each orbit, for each fixed γ<β. Since I(M;A|R)≤H(A|R)≤b_aux when A is a fixed b_aux-bit string, even a helper whose entire arbitrary computation is uncharged cannot overcome the bound with b_aux=o(U exp(V^γ)). More directly, for any b_aux the success satisfies δ log_2(1/ε_W)≤b_aux+1; this is an information-success tradeoff, not a theorem that a sub-threshold nonzero advice budget preserves negligible success unconditionally. For the stronger *success upper bound for short bit strings*, sum over all 2^b_aux possible messages and use (1) for each fixed message and tape: δ≤min(1,2^b_aux ε_W). This works for correlated/adaptive helpers because the actual passing event implies existence of a passing message. Both bounds have distinct uses; the information bound applies to variable distributions and low mutual information even when the nominal message space is polynomial-length exponential.

The standard E349 class cannot use a legitimate arbitrary full prefix-parity array to build a checked witness through a low-information interface satisfying this decoder hypothesis, unless the array's supplied interface conveys the amount in (2). It does not identify a small-information interface for arbitrary full arrays, nor prove a whole-theory nonproof beyond the existing hulls. It also does not bound mutual information required by unrestricted FP computation (an ordinary polynomial-time machine may compute PMM). The true native verifier, fixed endpoint orbits and exact inclusive clock are unchanged throughout.

The finite channel controls `experiments/information362.py` checked the information bound and advice-cardinality bound under 1800 seeded random finite helper/checker instances (1789 with positive success). They test the finite information calculus, not the asymptotic lower bound.
