# ROOT2319 — Precision-sensitive sparse GLN packing of actual proof-source checks

## Direct target and scope

ROOT2303 forced arbitrarily long one-sided actual Val chronologies from a hypothetical winning ordinary PV learner. ROOT2311 extracted exact low-rank nonnegative error counts, but turning these into phase matrices at precision O(1/N) is expensive. This cycle improves the GLN-style one-sided rank/height inequality to a **graded precision/rank obstruction even at precision independent of N**, and ties that to approximate local proof-checking, rather than assuming exact equality-phase matrices. It also gives an explicit actual Val family showing why one cannot retain a linear-in-N conclusion at fixed error. This is a necessary quantitative constraint on any proof-sensitive approximate extraction, not a derivation that all ordinary PV proofs admit such extraction.

## 1. Sparse digit-packing theorem

Let A be an N by N real matrix of rank r, with |A_ij|<=H. Fix integer p>=2 (primality unnecessary in this archimedean statement). Suppose each diagonal A_ii is within epsilon of an integer plus 1/p, and every lower entry A_ij (j<i) within epsilon of an integer. No condition on upper entries except |A_ij|<=H. Let 1<=k<=N and epsilon<=1/(8 p k (p-1)).

Take all p-ary vectors x in {0,...,p-1}^N with support size <=k. There are

    C_p(N,k) = sum_{j=0}^k binom(N,j)(p-1)^j

such vectors. All Ax lie in the column subspace of dimension r and in the sup-norm ball radius R=k(p-1)H. For distinct x,y, let i be their largest differing coordinate. Then the ith coordinate of A(x-y) is an integer plus (x_i-y_i)/p plus an error with magnitude at most 2k(p-1)epsilon. Indeed later coordinates cancel, earlier entries have near-integral phase, and the diagonal has phase 1/p. The nonzero digit difference is at most p-1, so its distance from any integer after division by p is at least 1/p. The error is <=1/(4p), hence the coordinate has absolute magnitude >=3/(4p).

Thus disjoint open balls of radius 3/(8p) about all Ax lie inside a ball of radius R+3/(8p). Volume in the r-dimensional column subspace (any linear Lebesgue measure and induced sup norm) yields

    C_p(N,k) <= (1 + 8pk(p-1)H/3)^r.                 (SP)

For binary p=2 and k=N this recovers the order of ROOT2303's full precision bound (a slightly stricter epsilon convention; actual sum of absolute binary differences <=N). For fixed positive epsilon and fixed p, take any k allowed by 8pk(p-1)epsilon<=1; N need not be bounded by 1/epsilon. In particular C_p(N,k)>=binom(N,k)>=(N/k)^k, so

    N <= k (1+8pk(p-1)H/3)^(r/k).                   (TAIL)

The binomial lower bound follows by multiplying (N-i)/(k-i)>=N/k, i=0,...,k-1. The same bound applies to any chronological set of rows whose own local lower and diagonal errors are sufficiently small: restrict to those rows and their matching columns; rank decreases and the lower pattern survives. Hence for every k the number of rows with local error <=1/(8pk(p-1)) is bounded by the right side (or fewer than k). This is a graded error-tail obstruction, not an assertion that an arbitrary approximate full matrix has small rank. The sparse proof admits stronger row-specific conditions: if every support pair in a chosen code satisfies sum_{j<=i}|x_j-y_j| epsilon_ij<=1/(4p) at its last differing i, the same packing conclusion holds with the size of that code. Sparse support is one transparent certificate.

## 2. Actual normalized proof checks and a tunable inequality

Use the actual fixed-width m portion of ROOT2311's chronology (actual canonical formula rows C_i, actual marked witnesses w_j, Val(C_i,w_i), not Val(C_i,w_j) for j<i). Let row i assign a probability distribution lambda_i on its genuine non-taut normalized clauses. A single independently drawn check examines that actual clause; no NP oracle. Let rho_i(w)=sum lambda_i(C) fail_C(w). Define the score

    A_ij = (1/2)(1-rho_i(w_j))^t.

It is the probability that t independent checks all pass, divided by two. All entries are between 0 and 1/2, diagonal exactly 1/2, lower <=(1/2)(1-gamma_i)^t when gamma_i=min_{j<i} rho_i(w_j)>0. Row 0 vacuously has gamma_0=1. This polynomial in the actual witness bits has degree <=3t for arbitrary normalized 3CNF. Squarefree monomial expansion over Boolean inputs gives one shared real factor width

    r_t <= sum_{d=0}^{min(m,3t)} binom(m,d).

The same argument works if a fixed proof-local randomized check produces a bounded-degree polynomial failure probability in a common witness feature map, but this requires an actual proof extraction; no generic claim for FP. For any fixed t,k and chronological group satisfying

    (1-gamma_i)^t <= 1/(8k),

SP at p=2, H=1/2 gives the necessary inequality

    sum_{j=0}^k binom(N_good,j) <= (1+8k/3)^(r_t).

No inverse-N precision hypothesis, no hidden phase denominator, no global SAT input universe. For variable width, charge separate width blocks; for actual short row-specialized descriptors (ROOT2311), substitute the shared feature dimension from the appropriate descriptor monomial family with degree 3t instead of 3. If proof supplies a smaller common rank r than the raw feature dimension, substitute it directly. The sparse bound may be informative for moderate t even when ROOT2303's all-digit bound is unavailable. Conversely a winning proof whose source violates this inequality cannot have all the asserted checks, rank and margins. It is not yet a contradiction for arbitrary W: ordinary proofs can hide arbitrary computations; none of m, common rank or gamma_i has been uniformly controlled. Sampling a single violated clause among many can be very weak. No new restricted model asserted.

## 3. Actual fixed-precision obstruction: exponentially many genuine forced-unit keys

A fixed absolute phase error cannot give a linear-in-N GLN conclusion even for actual Val and constant entry height. Take distinct binary words s_i of common length m; each row F_i is the legal raw unit-CNF forcing precisely s_i, and actual marked witness w_i=s_i. Then Val is exactly I_N. Encode bits as signs u_i in {-1,+1}^m and set

    A_ij = <u_i,u_j>/(2m).

Diagonal 1/2, |A_ij|<=1/2, rank<=m. If all off-diagonal normalized correlations |<u_i,u_j>|/m <=2epsilon, all lower phases approximate 0 within epsilon. Choose independent random signs. For each pair, Hoeffding (or exponential Markov using cosh(t)<=exp(t^2/2)) gives probability of violation at most 2 exp(-2m epsilon^2). Union bound gives existence for m>log(N(N-1))/(2epsilon^2). In particular fixed epsilon and m=O(log N) suffice. This is NOT a hypothetical winning W; these are genuine historical raw syntax / marked witness pairs and an explicit low-degree signed statistical check. It proves a sharp qualitative no-go: absent extra source information, no extension of the linear N<=r(h+log N+O(1)) bound to fixed epsilon can be correct even on exact identity Val. Indeed rank O(log N), H=1/2, so r log N=O(log^2 N). The signed score is a degree-one row polynomial directly corresponding to checking one actual unit clause (agreement fraction minus 1/2). For arbitrary fixed epsilon the SP theorem has logarithmic growth in N at fixed k; the example shows this order in N is necessary, although epsilon dependence remains unoptimized.

## 4. Verification and novelty scope

Historical actual raw Val, marked words, and native portfolio replay demonstrate the source-side pattern; the finite controls test exact rational p-ary separation for arbitrary upper entries, actual normalized clause score and forced-unit correlation. Lean checks the discrete arithmetic/error-distance pieces, not the real norm-ball volume proof, Hoeffding, or an ordinary PV proof extraction. This combines GLN half-phase packing with the actual proof-source error channels at coarser precision. Similar coding/packing methods are classical; no novelty claim without literature review. No unrestricted conventional independence, no GitHub push.

Final controls: 72 arbitrary-upper rational phase matrices, 50,268 exact sparse digit-pair separations; four complete actual native Q packets (595,118 record bits) across a genuine three-word fixed-width chronology and final YES. 256 crossed historical Val checks for 16 actual length-15 Hadamard unit keys, t=5, k=4, epsilon=16807/1518750 exceeds the previous 1/(8N) threshold, 2,517 sparse digit words and 4,000 sampled exact pairs. Another 256 actual crossed unit Val and correlation checks for 16 greedy length-96 words, max off-diagonal magnitude 1/8. Nine named Lean lemmas (three axiom-free; no sorryAx).
