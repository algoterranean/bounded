# G2308 — Local two-state weighting cannot produce a strict fixed-precision tensor deficit on an actual proof-generated triangular witness relation

**Result.** This is a no-go theorem for a natural GLN degeneration proposal, not a new independence theorem. It strengthens the single mixed-count example of G2300 to *every uniform local polynomial weighting* of the actual source-derived binary Val relation of ROOT2303, at any prime and any central valuation. It isolates the genuinely nonlocal information a successful proof-source extraction must supply.

## 1. Genuine source matrix and candidate operation

ROOT2303 starts with a hypothetical winning ordinary finite learner W, successively restarts it on the native witness-catalogue solver E_S, and promotes a truly satisfying W-nominated witness whenever the catalogue returns an actual uncovered NO. Its cross matrix V_ij=Val(F_i,w_j) is upper triangular, diagonal 1, and integral unimodular, for every externally finite N. No future-witness validity assumptions are needed. This is conditional on a winning W; the literal finite historical fixture is a limited learner, not a universal refuter.

Suppose one applies a common local polynomial weight f_0(z) to each invalid cell and f_1(z) to each valid cell, with no dependence on row/column or history beyond that single bit. This describes any sum over local two-state witness-label channels whose total polynomial weight depends only on the bit (including any fixed number of auxiliary local channels). The resulting matrix is exactly

    P(z)=a(z)J + b(z)V,   a=f_0, b=f_1-f_0.

Let D be its degree, N>=2, p prime, v>=0, and suppose a designated coefficient P_d is p^v times an invertible matrix mod p (i.e. P_d is entrywise divisible by p^v, and P_d/p^v is invertible mod p). This is the minimum central target of G2300; that theorem needs an additional strict Newton-slope gap to protect the amplified coefficient. We need no slope assumption here. At a node in an unramified extension ring, let t_i be the N truncated Smith valuations at cutoff v+1 (zero pivots assigned v+1).

**Theorem:** among any set of >2D distinct residue nodes there is a node with sum_i t_i <= Nv. In particular at p=2, v=1, r1=rank mod 2 and r2=factor width mod 4 satisfy r1+r2>=N at that node. Thus no uniform strict fixed-precision Smith-profile deficit as required by G2300 can be achieved by this local weighting, even with a genuinely proof-generated triangular V. Coherent coefficient perturbations divisible by p^(v+1) preserve all these truncated profiles; G2300 allows such perturbations at even greater fixed precision to retain its Newton gap.

## 2. Proof

Let beta=min valuation of coefficients of b and alpha similarly for a (infinity if zero). Since N>=2, V has a strict lower zero and a diagonal one; central divisibility implies p^v divides both a_d,b_d. If b_d/p^v were zero mod p, central matrix rank would be at most 1, contradicting invertibility. Hence beta<=v and b/p^beta is a nonzero residue polynomial.

We use two facts. At a node where b has valuation beta, bV has inner factor width N mod p^(beta+1) because it is p^beta times unimodular. Since bV=P-aJ and aJ has width at most one, subadditivity gives width(P mod p^(beta+1))>=N-1. Equivalently at least N-1 Smith valuations are <=beta. This fact requires no control on V's upper triangle. Secondly, the matrix determinant lemma is an integral polynomial identity:

    det(aJ+bV)=det(V) b^(N-1)(b+a sigma),
    sigma=1^T V^(-1) 1 in Z.

It holds by a rank-one determinant expansion, including b=0; no division by b in the identity.

* If beta<v: choose any node outside the at most D roots of b/p^beta. The N-1 small pivots and one truncated pivot give sum t_i <= (N-1)beta+v+1 <= Nv (using N>=2).
* If beta=v and alpha<v: avoid the roots of both a/p^alpha and b/p^v (at most 2D total). Every entry divisible by p^alpha, and a strict lower entry is a of exact valuation alpha; hence one pivot is alpha. Together with N-1 pivots <=v and the cutoff, sum t_i <= alpha+(N-2)v+v+1 <= Nv.
* If beta=v and alpha>=v: divide the polynomial matrix by p^v. Its mod-p determinant is det(V) (b')^(N-1)(b'+a' sigma), where a'=a/p^v and b'=b/p^v. Both scalar factors are nonzero polynomials: at degree d their coefficients are nonzero by the central coefficient's invertibility and the same determinant identity applied to that coefficient. Avoid their at most 2D roots. At the remaining node P/p^v is invertible, so every pivot has valuation v exactly.

This proves the assertion over any unramified coefficient field used for loss-free GLN evaluation. For p=2,v=1, sum t_i=2N-r1-r2. More generally by AM-GM, for every 0<x<=1 the single-copy tilted truncated-profile rate x^(-v) sum_i x^(t_i) is >= N at this node. This rules out the uniform exponential-deficit argument of G2300, not all conceivable interpolation estimates or cancellation-aware bounds. In a k-copy interpolation the usual Dk+1 nodes already exceed 2D whenever k>=2; there is no need for N-dependent extension degree. The weighted bound on actual factor widths is an upper bound; a failure of that bound does not itself exclude a finer exact tensor argument.

### Stronger exact obstruction for repeat-copy low width

In the first two cases the matrix at the good node has at least N-1 pivots of valuation <=v, so its k-fold tensor has width at least (N-1)^k mod p^(vk+1), irrespective of high-pivot valuations. In the third case it has exact width N^k. A genuinely strict constant-factor <(1-delta)^k N^k node-width upper bound with fixed delta>1/N is therefore impossible on repeat copies of these scalar weights. If independently differing scalar weight polynomials are allowed, choose nodes avoiding all at most 2D roots per copy when the node count exceeds 2D times the copy count. This is paid O(Dk) evaluations, not a statement about the minimal original Dk+1 nodes. No claim a node gives exact width N^k in every case.

### Sharp generalization to a low-rank baseline channel

Instead of common J alone, take P(z)=b(z)V+C(z) where C evaluated at each node has modular factor width <=q at precision v+1, with 0≤q≤N and beta<=v. At any node avoiding roots of b/p^beta, the same subtraction argument implies width(P mod p^(beta+1))>=N-q. Therefore truncated mean sum <=(N-q)beta+q(v+1), and repeat-copy exact tensor width at least (N-q)^k modulo p^(vk+1). Thus a constant fractional strict deficit cannot follow from a baseline channel of sublinear width q=o(N). This generalization assumes the active V coefficient valuation beta<=v; it is not derived merely from central invertibility for arbitrary C. At v=1 and beta=1, any strict deficit of epsilon N requires q>=epsilon N. This quantifies a necessary amount of genuinely additional source interaction.

## 3. Meaning for strategic target

ROOT2303's actual promoted witness relation has a hard triangular diagonal, so Val-bit-only polynomial weighting cannot expose a uniform strict Smith-profile deficit. Even arbitrarily many local auxiliary channels collapsing to two states do not help. A successful GLN source normalization must exploit information from the actual proof terms/physical histories beyond binary Val, with a proof of an arithmetic rank/height bound on that richer representation or a stronger cancellation-aware method. The ordinary constraint that the finite learner's terms are FP provides none of these. This is a specific obstruction to a plausible proof technique, not a refutation of the underlying conditional independence conjecture or of stronger tensor methods.

## 4. Verification

Replay actual ROOT2303 native witness-catalogue promotion test (four actual positive witnesses, nonzero upper triangle); independently check exact two-state weights, modular Smith profiles via unramified residue extension nodes, determinant expansion and search for good nodes with random local polynomials, at p=2,3,5 and several central valuations. Check ideal perturbations preserving truncated pivots. Lean arithmetic support covers rank-width deficit implications, cutoff profile bounds and the binary rank-sum identity. The matrix theorem is mathematical; no full matrix library or generic proof term formalization, no independence theorem. No push.

Final successful full native replay: 5 genuine limited-learner portfolio restarts, 4 promoted witnesses, 14 full Q packets / 4,728,450 bits, and the literal V=[[1,1,1,0],[0,1,1,1],[0,0,1,1],[0,0,0,1]] with sigma=2. Independent raw-only replay (16 actual Val entries) matches the matrix. 315 local polynomial variants, 1,575 exact residue-node Smith profiles and 1,575 individually coefficientwise-coherent node perturbations (not one globally fixed perturbation per whole node profile), 1,301 good nodes, 2,602 tensor survivor checks and 432 low-factor baseline controls. Six named Lean local arithmetic theorems, no sorryAx (ordinary propext and Quot.sound). Full matrix theorem remains mathematical, as above.
