# C1106 — Weak matrix rank and diagonal tensor rank
December 25, 2026. First-pass mathematical research note, not publication-ready. Text proofs and finite controls; no new Lean-checked independence theorem in this pass.

## Exact open targets
[Garlík, Gryaznov, Ren, Tzameret, The Weak Rank Principle: Lower Bounds and Applications](https://arxiv.org/abs/2608.08760), full §9.2.1: WRank_p is the universal assertion in the conservative FAC0[p] expansion that no literal 2n-by-n A and n-by-2n B over F_p multiply to identity. Every fixed positive fractional gap gives the same axiom strength; Theorem 9.12 derives Smolensky MOD_2 lower bounds for odd p with n in Log and precise size guards. §3 proposes WRank as lower-bound candidate for AC0[p]-Frege. PCR/SA size bounds do not establish nonproof in V0(p).
[Garlík, Gryaznov, Lu, Santhanam, Tzameret, Meta-Mathematics of Algebraic Complexity](https://arxiv.org/abs/2610.33938), full §4, Definition 4.1, Theorems 4.2–4.3 and Corollary 4.4: diagonal TRank^m_n(r) refutes an n-term CP decomposition of the order-r diagonal tensor with m nonzero diagonal coordinates, m>n. Paper proves PCR_F2 lower bounds and conditionally derives stronger constant-depth IPS bounds from sufficiently strong IPS bounds for growing-order tensor instances. These remain targets.
StrongRank_p means prohibition at every m>n, not just 2n. Fixed fractional gap amplification uses fixed tensor power k with (1+epsilon)^k≥2. Strong m=n+1 would need growing k≈n log 2 and superpolynomial dimensions.

## A. True universal rank facts do not supply kernel witnesses
Let U_p be the true universal theory in the conservative expanded language for V0(p), containing its universal axiomatization. It has FAC0[p] functions; bounded checking quantifiers can be replaced by the corresponding characteristic functions. WRank_p, StrongRank_p and fixed-order diagonal tensor rank prohibitions with actual matching-characteristic operations belong to U_p.
KNE_p requires every literal m-by-n finite-field matrix with m<n to have a represented nonzero v satisfying Av=0, optionally with actual product-prefix certificates. Standard true, verifier FAC0[p].

**A1. U_p does not prove KNE_p, even for fixed-band deficiency-one recurrence matrices.** In particular V0(p)+StrongRank_p+any true universal axioms of this language does not prove KNE_p; soundness excludes a proof of its negation.

Proof: Herbrand extraction from a proof of the bounded-witness totality sentence yields finitely many FAC0[p] candidate term tuples. Select the first satisfying the FAC0[p] verifier. This would find the kernel witnesses in FAC0[p]. Choose prime q != p. For bits b_0,...,b_(N-1), create columns s and x_(t,j) for 0≤t≤N,0≤j<q; rows x_(0,j)-s δ_(j,0)=0 and x_(t+1,j)-x_(t,j-b_t mod q)=0. Literal entries 0,1,-1 with fixed rectangular AC0 addressing. There are 1+q(N+1) columns, q(N+1) rows. A nonzero solution forces s≠0, else all x vanish by recurrence. Induction forces x_(t,.)=s e_(sum_(u<t)b_u mod q). Its final q entries compute MOD_q, contradicting distinct-prime Razborov–Smolensky. This is G943's actual hard matrix, now explicitly calibrated to the native FAC0[p] WRank_p axiom in the 2026 paper via direct universal-theory witnessing. G943 already established analogous supplied-trace separation, so novelty must be scoped.

Smaller families: x_(t+1)=(-1)^b_t x_t over odd F_p; for p=2 use M=[[0,1],[1,1]] of order 3, x_(t+1)=M^b_t x_t, initial x_0 in span(e_1). In both cases deficiency one, and extraction of all states gives the distinct-prime modular-prefix chart by bounded comprehension. Conversely the prefix chart constructs a kernel witness. Audit explicit internal row encodings in Lean rather than claim finished mechanization; see prior G943 §7 for supplied-data family.

General preservation: adding true universal axioms to the conservative expanded language cannot increase the provably total bounded-witness function class, by standard Herbrand extraction, verification and selection. It may increase provable universal statements. This application to WRank clarifies the proof-strength/computational-power frontier; it is not a new general witnessing theorem.

Direction caution: AB=I implies Bv=0 only if v=0 (A(Bv)=v). Given actual represented modular-sum associativity, KNE⇒StrongRank. Audit that associativity internally; external nonproof A1 does not rely on this direction. A1 does NOT prove V0(p)⊬WRank_p. Computationally closed substructures of true full models preserve universal rank prohibitions. Existing witness-omission hulls cannot falsify them. A countermodel to WRank itself needs an internally genuine compressed identity not inherited from a true ambient with absolute product. No such model yet.

## B. Tensor/matrix transfer
All-ones diagonal support, field F. Write X_h(i,k) for factors.
P_I(X)=Σ_k Π_h X_h(i_h,k) - δ_(i1=...=ir).
Matrix residual F_ij(A,B)=Σ_k A_ik B_kj - δ_ij.

**B1 (rank-preserving projection).** Set A_ik=X_1(i,k), B_kj=Π_(h=2)^r X_h(j,k). Then F_ij becomes exactly P_(i,j,...,j). Matrix rank prohibition at (m,n) entails same-parameter diagonal tensor rank prohibition. Not the reverse.
Fixed r,p: FAC0[p] bounded-comprehension substitution, copy literal product-sum trace from selected coordinates. F_2 variable r product is AND where dense coordinate addresses represented and bounded. Odd p variable r must check iterated multiplication interface.

Ordinary IPS: if C(A,B,U) satisfies C(A,B,0)=0,C(A,B,F)=1, substitute above and map U_ij to corresponding tensor placeholders, constant additive depth and polynomial size overhead. Boolean IPS over F_2: map Boolean placeholder for product B_kj via
  Π_(h=2)^r t_h² − Π_(h=2)^r t_h
    = Σ_(s=2)^r (t_s²−t_s) Π_(h<s)t_h² Π_(h>s)t_h.
Replace only the indicated Boolean residual factor by its placeholder. It vanishes at zero placeholders and specializes to original residual. Constant additional depth, polynomial overhead with shared subexpressions, including growing r. Thus sufficient diagonal TRank IPS hardness entails corresponding matrix-rank hardness, with parameters and depths tracked; no established hardness.

Direct upper certificate: select n+1 diagonal coordinates, project to A,B, let C=det(AB−U)−det(AB). At U=0 gives 0; at U=AB−I gives 1 since det AB=0 identically (factor width n). Standard determinant circuits give polynomial-size polylog-depth IPS, and explicit determinant expansion gives constant-depth size exp(O(n log n)) plus input-product overhead. Not polynomial-size constant-depth.

**B2 (power-gap reverse lift).** Given A∈F^(m×n),B∈F^(n×m), use K=(k_2,...,k_r) indexing n^(r−1) terms. Set
  X_1(i,K)=Π_(s=2)^r A_(i,k_s),
  X_s(j,K)=B_(k_s,j), s≥2.
Then each tensor coordinate is Π_(s=2)^r (AB)_(i_1,i_s), by distributivity. Hence AB=I implies the diagonal decomposition at width K=n^(r−1).
Tensor residual maps in IPS to:
  Σ_(s=2)^r U_(i_1,i_s) Π_(2≤t<s)(AB)_(i_1,i_t) Π_(s<t≤r) δ_(i_1,i_t).
U are matrix placeholders. Telescoping verifies zero at U=0 and original residual when substituted. Boolean axioms use same telescoping identity as B1. For fixed r polynomial overhead in m,n, constant additive depth. Matrix lower bound at m>n^(r−1) transfers to diagonal TRank of width n^(r−1) if overhead negligible. Audit actual modular sums internally rather than assume.
Limits: m=2n ordinarily fails the needed gap for r≥3. A source exp(Ω(n^ε)) maps to exp(Ω(K^(ε/(r−1)))) only where overhead negligible; growing r loses fixed exponent. Determinant expansion upper bound rules out exp(K^fixedε) lower through this width loss at depths allowing determinant expansion and with ordinary polynomial-scale dimensions. The LICS growing-order target remains open.

**B3 (factor-preserving reverse obstruction).** Let m≥2, A square invertible, B=A^(-1), r≥3. Diagonal order-r decomposition into m terms whose first-mode factor columns are exactly A exists iff A is monomial. Applying B to first mode makes kth slice Σ_i B_ki e_i^(⊗(r−1)). This must be rank one (only kth term survives); flattening rank equals size of row support of B, since r−1≥2. Every row nonzero, so each has exactly one nonzero entry, distinct positions by invertibility. Thus A,B monomial. Converse rescale/permuted coordinate basis. Example over F_2 A=B=[[1,1],[0,1]]. This rules out arbitrary-first-factor-preserving same-width lift even on satisfiable square controls; not arbitrary IPS reductions.

## Checks
Run python check_rank_bridges.py. 7,168 lift coordinates, 2,340 projections, 18,900 residual identities, 1,071 canonical kernel solutions including actual full-row-rank matrices, and all 256 candidate second/third factor matrices in the obstruction example. Finite controls, not asymptotic proof or independence.

## Next loop C1107
1. WRank: investigate exact AC0[p]-Frege lower-bound literature/translation and alternative nonstandard models (not inherited true universal hulls). Seek actual conditional reductions or new proof-complexity obstruction; do not quietly weaken target. If blocked by modular Frege barrier, report precisely.
2. Tensor: find rank-preserving or near-preserving reverse IPS substitution beyond fixed first factor; examine pivot/slicing/symmetry, aim to avoid power-gap loss. Prioritize rigorous novel reduction or limitation, no false growing-order claim.
3. Formalize projection, lift/telescope, and recurrence kernel readback in Lean if toolchain available; algebraic identities and bounded encoding separate from external independence. Check G943, G938, Paper IV prior work first.
4. Report concise summary after each loop, keep sources and checks durable. No public push without separate instruction.
Additional primary references: [Cook–Nguyen](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf) universal conservative expansions/witnessing; [Smolensky](https://people.cs.umass.edu/~immerman/cs601/Smolensky.pdf) different-prime circuit separation; [Cook–Fontes](https://lmcs.episciences.org/716/pdf) linear algebra strength. Prior project G943 §§1,2,5,7 and G938 contain related supplied-rank independence and preservation. Novelty of new application and IPS transfers unestablished pending literature audit.
