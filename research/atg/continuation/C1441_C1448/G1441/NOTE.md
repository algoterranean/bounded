# G1441 — A genuine mixed cut of canonical native transcripts detects prime-power witness structure without multiplicity weights

## 1. Source-specific construction

Assume the fixed winning safe-class learner W_s and the literal R1436.1 canonical full passing transcript section Sec(A,a) and retraction Ret(A,Z). (Those results are mathematical, conditional on a winning source and the stated exact native transport, not unconditional ordinary-PV theorems.) For every target legal CNF F(z) on n assignment bits construct a legal CNF A_F(z,x,y,g), where x,y encode labels 0,...,4, and g consists only of uniquely determined acyclic Tseitin gate variables. The Boolean gate predicate is

    label(x)<5 AND label(y)<5 AND
    [ (Val(F,z) AND B_1[x,y]) OR (NOT Val(F,z) AND B_0[x,y]) ],

where B_1=J_5-I_5 and B_0=(J_3-I_3) ⊕ I_2. Both are ordinary 0/1 matrices; no artificial coefficient weights, duplicated assignments, or free witness padding are used. F(z) is computed by its actual native raw evaluation circuit, not by a SAT oracle. Standard acyclic gate equalities enforce one unique g for each legal satisfying (z,x,y). Include tautologies for otherwise absent bits and use the canonical contiguous-index raw convention. The formula and all explicit gate assignments have polynomial size in raw |F|, with unary indices allowed.

Define the tensor E_F(z,x,y) by summing over actual canonical full passing transcripts Z for the R1436 transformed learner on its fixed physical early-YES solver:

    E_F(z,x,y) = # { Z : Canon(A_F,Z), and Ret(A_F,Z) has coordinates z,x,y }.

Each actual full passing transcript in this sum is a genuine source-derived certificate: retain the native replies, use original Q, and check the exact canonical section equality. By the canonical section/retraction and unique gate extension, the fiber contains exactly one transcript when the displayed Boolean predicate is true, and none otherwise. It follows that E_F is an actual 0/1 three-leg tensor (no multiplicity), with mixed witness cut

    E_F(z,−,−)=B_{Val(F,z)}.

This contraction intentionally retains the two genuinely different assignment registers x,y and fixes the actual z slice. It does not add a diagonal identity tag or copy z into both matrix legs to claim extra rank. The transcript itself may be longer, but its unique section is FP constructible from a known valid (z,x,y,g), and its witness retraction gives precisely those coordinates. For any edge in B_1 but not B_0, e.g. x=0,y=3, a genuine canonical passing transcript over that edge exists iff F has a genuine satisfying assignment; Ret recovers that assignment. Conversely given a witness z of F we construct the corresponding actual transcript, computing g and using Sec. All operations FP in explicit words. Thus the mixed slice gap is tied to recoverable actual source witnesses. It is not merely a weighted scalar count or a nominal terminal output label.

## 2. Exact integral comparison, local precision, and amplification

For m≥2 the Smith factors of J_m-I_m are 1 repeated m−1 times and m−1. Indeed its rational determinant is (m−1)(−1)^{m−1} (eigenvalues m−1 on the all-ones line and −1 on its complementary hyperplane). The minor on rows 1,...,m−1 and columns 2,...,m has determinant ±1: subtract its final column from each of the first m−2 columns; these differences are distinct negative unit vectors in rows 2,...,m−1 and the remaining column is all ones. Therefore the gcd of (m−1)-minors is 1, all the first m−1 invariant factors are units, and the last is m−1.

Hence B_0 and B_1 have integer Smith profiles (1,1,1,1,2) and (1,1,1,1,4) respectively. They have identical ranks over Q and every residue field: 5 except rank 4 in characteristic 2. They are not integrally equivalent. At prime p=2 and precision s≥1, the least rational rank of a 2^s-congruent matrix over Z_(2) is r_s=#Smith valuations<s (ROOT1439 proof). The profiles for precision 1 agree (4), but precision 2 is 5 for B_0 and 4 for B_1. Every coefficient is an actual acceptance bit 0/1; the nonunit directions arise only from the Smith geometry of the overlapping mixed witness support. They are not artificially inserted integers or witness multiplicity.

For tensor power N, the Smith valuations are sums of N independent positions with four 0's and one positive valuation a=1 or2. Thus

    R_a(N,s) = sum_{j : a*j<s} binom(N,j)4^{N-j}.

The normalized omitted rank follows a Bin(N,1/5) law. For any fixed t in (1/5,2/5), choose s_N=ceil(tN). Hoeffding shows R_1(N,s_N)/5^N tends to 1 exponentially fast and R_2(N,s_N)/5^N tends to 0 exponentially fast (the rounded threshold changes constants only). E.g. t=3/10 separates means by at least 1/20 in the binomial fraction; for all sufficiently large N the probability bounds are exponential with a fixed positive constant. This is an exact same-precision, same-dimension separation, uniform in F,z. Independently the weighted spectral test θ=1/2 gives

    Z(B_0)=4+1/2=9/2,       Z(B_1)=4+1/4=17/4,
    Z(B_0)/Z(B_1)=18/17.

To restrict B_1^⊗N to B_0^⊗N using c disjoint integral copies requires c≥(18/17)^N by ROOT1439 rank monotonicity. The normalized log price ≥log(18/17)>0. Both directions have cost 1 if the slice is B_0 compared with itself. The direction matters: B_1 is more divisible and obtains a cheaper local geometric profile; converting it to B_0 is the obstructed direction. At field base changes the entire distinction disappears.

Global accounting is explicit for these fixed two-site slices. Each B_0 has determinant-divisor Δ=2, each B_1 has Δ=4. For each N, the mean p-adic valuation of all 5^N invariant factors equals Na/5 exactly (globally sum log primes since only 2 appears). The normalized determinant-height inequality therefore charges at most (a/5) log2 per copy for rank omission at precision s_N (ROOT1439 general statement). E.g. for the high-a case, where almost all rank is omitted, t log2 <(2/5)log2. The local saving is a genuine nonunit direction intrinsic to the 0/1 incidence geometry, paid by determinant height rather than count multiplicity. The per-copy charge is independent of F,z and no hidden coefficient-size factor grows with witness counts. This is an elementary two-leg local/global calculation and not a fresh result on general ADL existence or arbitrary placed tensor spectra.

## 3. What the source supplies and the remaining barrier

The construction measures a real actual finite W transcript relation, conditionally upon W existing; it avoids the earlier direct deterministic trace incidence unit-minor obstruction by mixing two separate witness registers, and uses no uncontrolled multiplicity. It also yields a polynomial-size raw source formula for which the literal canonical transcripts include every witness in a genuine source-dependent local rank-drop slice. It is not a claim that minimal W itself chooses these mixed variables or uses a low-cost integral conversion. The ability to form A_F or its canonical transcript relation follows from the exact W pullback, not from an ordinary-PV derivation of a source-wide geometric restriction. In particular A_F is always SAT, and its positive transcripts outside the flagged edge do not certify F. Selecting z from a rank-drop slice amounts exactly to finding F's witness.

For each z the mixed slice criterion uses only the actual Boolean verifier, so checking it after z is supplied is FP (already equivalent to Val(F,z)). A uniform FP procedure deciding whether ANY z yields a low-rank precision-2 slice would decide SAT; a uniform FP finder of such z on all positive F yields SAT search. A sound polynomial-size verifiable certificate that all slices have rank 5 at precision 2, complete on every negative F, would put UNSAT in NP. The same with polynomial length-advice would put coNP in NP/poly and contradict PH infinite. Thus actual source coverage of canonical transcripts and uniform per-copy amplification do not by themselves supply complement certificates. The precise missing bridge is a W-derived, sound, compact integral comparison of the whole mixed tensor against the all-B_0 baseline, or some independently checkable certificate excluding all rank-drop slices, not a proof of a bound at one selected z.

In particular one cannot infer a uniform constant gap for the global set of all z by simply averaging identical-height slices. The fraction of B_1 slices is #SAT(F)/2^n and can be 2^{-n}; the average one-copy Smith valuation difference is exactly that fraction/5. Tensor powers of the average profile preserve this small per-copy difference, so no uniform lower bound independent of n follows from this averaging argument. One can choose a rank-drop slice existentially, but that is exactly the missing witness. This is why the combined ROOT1439 weighted diagonal has a different actual strength: its deliberate valuation padding makes a rare witness visible in a global comparison, whereas this unweighted mixed-cut construction shows that intrinsic nonunit directions can occur in an honest source tensor with no artificial padding. Neither provides the source-wide negative comparison yet.

## 4. Arithmetic trace check (ROOT1439)

If 1=Σ_i A_i(x,y) C_i(x)+Σ_j B_j(x,y) D_j(y) in the integer Boolean quotient, and χ_P(y) is the actual indicator that all prefix predicates hold (D_j(y)=0 on accepted y), multiplying by χ_P and summing all Boolean y gives exactly 1·#P = Σ_i [Σ_y χ_P(y) A_i] C_i in the x Boolean quotient. A genuine successful prefix implies #P>0. At least one of m+1 distinct primes p is a nondivisor when m is the actual bit count of y, since their product exceeds 2^m. Testing modular identities certifies negative F without recovering a hidden prefix, provided one has compact exact certificate representations and knows/reconstructs a nonzero scalar modulo p. If y variables are auxiliary extension variables whose validity depends on x, the prefix indicator need not be x-independent and the right-hand target is then #P(x), not a nonzero scalar: the direct trace lemma needs genuinely disjoint x,y constraints. Also no uniform small-width representation follows from an arbitrary EF proof. These are scope cautions, not objections to ROOT's stated disjoint product lemma.

Local evidence is finite support checks of 0/1 matrix determinant divisors, rank precision profiles, spectral powers and uniquely determined Boolean witnesses; no full Lean native proof formalization. No push/commit.
