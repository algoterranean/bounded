# PI-208 · Exact multiple integer evaluations and the peak-width/number tradeoff

Cycle 522. Dependencies [PI-207](fingerprint514.md), [E509](../results/E/cycle509.md), [L516](../results/L/cycle516.md), [E517](../results/E/cycle517.md), [PI-205](canonical_color498.md), [G511](../results/G/cycle511.md), [Z521](../results/Z/cycle521.md). Original actual native marked v1, true origins, W, D, unread append-only output, arbitrary genuine answer and inclusive Q unchanged. This reduces the largest arithmetic accumulator in the exact multiset replacement while retaining the literal ground-diagram semantics. It does not prove bounded graph width or all-stage satisfiability.

## 1. Exact equality at m fixed small integer points

For one actual symbol list, use PI207's injective complete r-bit record encoding, with fixed distinct syntactic IDs preserved and key/payload syntax. Let R=2^r, m≥1, actual records X=(x_i) with 0≤x_i<R, and guessed sorted records Y=(y_i) of same format. Fix m integer points
    t_j=R+j,  j=0,...,m−1.
Require each exact positive integer product
    P_X(t_j)=∏_(i=1)^m(t_j−x_i) = ∏_(i=1)^m(t_j−y_i)=P_Y(t_j).
Each factor at least 1, because points exceed every possible record code. No modulus, random prime, probabilistic collision bound, or arbitrary algebraic extension is used.

The monic integer polynomials P_X,P_Y of degree m have difference D of degree at most m−1 (or zero). If all m point products match, D has m distinct integer roots and so is identically zero, by elementary root-factor division over the integers. Thus P_X=P_Y and each root multiplicity matches, exactly as PI207. Conversely a permutation gives equal products at every point. This also works at m=1 because the constant difference vanishes at one point. We do not claim m small-point evaluations are universally necessary for the special family of integer-root polynomials.

Let ℓ=ceil(log₂(R+m)), so every factor <2^ℓ. Each complete product is <2^(mℓ), and prefix products can be stored without overflow in W=mℓ bits (use one extra bit harmlessly). Thus peak arithmetic product width is O(m(r+log(m+1))), instead of O(m²(r+1)) for PI207's one enormous base point when m grows. There are m different equality checks, each on two products of m factors. Evaluate them sequentially if the resource is temporary arithmetic storage, reusing work while retaining the actual original/guessed record data; literal CNF still contains deterministic gates for each check. With schoolbook bounded add/subtraction and multiplication, a loose total gate upper O(m² W²) is polynomial; this may be a useful tradeoff but is not an actual near-linear circuit claim.

As in PI207, require the guessed list strictly ordered by (actual semantic argument key, unique syntactic ID), and adjacent equal semantic key payload agreement. Exact multiset equality makes the guessed sorted list unique per actual colored satisfying ground diagram, so every actual function/relation congruence holds iff this replacement does. Deterministic full gate equivalences give unique auxiliary extension (else use projected counts). All actual ground and type formulas remain. Hence the actual ground stage and this multi-evaluation stage are equivalent (also count-preserving for the stated deterministic witness); the PI205 canonical term labels yield one extension per distinct unlabeled ground diagram, if desired. Standard truth remains separate from the exact PI203 nonproof dual.

Z521 independently checks the integer root bound and exact multiset permutation from m distinct evaluations in pinned Lean. E517 gives an explicit proof-resource argument for these m consecutive points using bounded unsigned finite differences and actual EF/PV proof transport. The present result establishes finite algebra and arithmetic encoding, not a separate assertion that arbitrary semantic polynomial identities have feasible proofs.

## 2. A continuous deterministic number-width tradeoff

There is also an exact intermediate scheme using s fixed integer product comparisons for any chosen ordinary 1≤s≤m, with a larger positive starting point than §1 when s<m.

As in PI207, all elementary symmetric coefficients e_j(X), e_j(Y) lie in [0,H) for the loose uniform H=2^(m(r+1)+1). Thus every coefficient of D=P_X−P_Y has magnitude <H. (Indeed the tighter 2^(m(r+1)) bound already suffices.) For any nonzero integer polynomial D having s distinct positive integer roots t_1,...,t_s, successive monic synthetic division gives
    D(T)=Q(T)∏_(i=1)^s(T−t_i)
with Q∈Z[T] nonzero: after division by T−t_1, all remaining t_i are still roots, since t_i−t_1 is a nonzero integer. Let a be the smallest index of a nonzero coefficient q_a of Q. Because all t_i>0, the constant term of the factor product is nonzero (±∏ t_i), and the coefficient of T^a in D is exactly q_a·(±∏ t_i). In particular
    max coefficient magnitude of D ≥ ∏ t_i.
There is no cancellation of that lowest nonzero coefficient. This yields an arithmetic *height versus number of roots* criterion, not just degree root count.

Choose ordinary
    b_s = max(r, ceil( (m(r+1)+1)/s )+1),
    t_j=2^{b_s}+j,  j=0,...,s−1 .
Each t_j≥R, so product factors are positive, and ∏_j t_j≥2^(s b_s)>H. If all s evaluations agree, the preceding lowest-coefficient bound contradicts D≠0. Thus exact multiset equality follows for this whole family of deterministic choices; conversely a permutation agrees. For s=m, §1 is slightly tighter and needs only degree. For s=1, this is comparable to PI207's large one-point evaluation (can use its exact tighter chosen base and coefficient block proof). Nothing is probabilistic or dependent on input-specific key distribution, and no primality/factorization search is needed.

Each t_j<2^{b_s}+s, each product fits
    W_s = m(b_s + ceil(log₂(s+1)) + 1)
bits (deliberately safe). Asymptotically
    W_s=O(m r + m²(r+1)/s + m log(s+1)).
Peak arithmetic width decreases as s increases. Total explicitly written product output bits across s equalities are O(m²(r+1)+s m log(s+1)), up to constants; no free disappearance of the full multiset information. With m s bounded multiplications for two lists and schoolbook W_s-bit arithmetic, O(ms·W_s²) is a loose total gate upper. For example choosing s≈√m trades O(√m) separate comparisons for O(m^(3/2)(r+1)+m log m) accumulator width. These are concrete size/register estimates, not inherent lower bounds for all arithmetic encodings. The exact uniqueness/adjacent-key semantics and canonical counting of §1 apply equally to every s because all these tests characterize the same multiset equality.

The height argument is a mathematical integer-polynomial result. E517's polynomial literal proof transport is established for m consecutive small evaluation points; **no polynomial EF transport for every intermediate s is asserted here**, since it would need a checked bounded coefficient/synthetic-division derivation with its own proof arithmetic. Semantic exactness alone is not that proof theorem.

## 3. Structural tradeoff and scope

L516's explicit evaluation graph connects each of s separately retained arithmetic chains to every original record: in that unsimplified dedicated representation a K_(m,s) minor gives a genuine width obstruction, even when an execution schedule evaluates channels one by one. A single larger integer accumulator does not carry small bitwidth; conversely many smaller products need not yield small total graph width. Together these results supply an explicit continuous resource tradeoff in exact multiset constraints, not a universal impossibility theorem for alternative factorizations. G519 considers distinct finite signature/valuation criteria under a supplied explicit alphabet; no global palette bound is presumed here. Neither the existence of a genuine small decomposition of all actual PV ground stages nor an all-stage positivity certificate follows. The original true-L₂ premise is still needed for independence, and fixed L₂ is not equivalent to full P≠NP.

[Finite controls](../experiments/multipoint522.py): exhaustive small multiset injectivity across small m point evaluation and multiple s height schemes; exact explicit finite root/lowest coefficient checks and complete-record sorted certificate tests. These are finite integer arithmetic identities, not an actual all-stage solve, universal graph lower bound, or complete EF proof implementation.
