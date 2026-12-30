# ROOT2015 — Even the enlarged IO-A premise forces resource-bounded NP smallness

## Result

The C2007 direct positive model deliberately weakened its witness-runtime premise from IO-T_iter-US to IO-A-US (every fixed finite A iterate is 2^{o(n)}). Earlier L1582 showed that ordinary polynomial-time weak tally search forces p-measure(NP)=0. It is important to determine whether the much larger new time allowance escapes that objection. It does not. We prove a stronger quantitative obstruction that does not depend on any particular finite tower or A definition.

**Theorem.** If NP has nonzero global resource-bounded p-measure, then there is one NP language L that is nonempty at every sufficiently large length and has no infinite subset decidable in deterministic time 2^{o(m)} on length m. For every fixed positive integer q there is an actual polynomial-time unary marked-CNF generator g_q that is SAT at every sufficiently large unary length n, such that every deterministic finder of time 2^{O(n^q)} supplies genuine marked assignments only finitely often. In particular, the weaker total-only version of IO-A-US is false under nonzero p-measure(NP), and thus IO-A-US implies p-measure(NP)=0.

This is an unrelativized conditional barrier using one familiar resource-bounded-measure conjecture, not a derivation from bare P != NP or ordinary OWF or PH noncollapse. We do not say the Lutz conjecture is universally accepted. It is a recognized strong hypothesis whose consequences now calibrate even the substantially enlarged runtime allowances for the direct positive model.

## 1. One p-martingale against every infinite subexponential subset

Order all binary strings by length then lex, and let a characteristic sequence enumerate membership of an arbitrary language in that order. Enumerate ordinary deterministic programs M_1,M_2,... with index-to-code generation polynomial in i (take binary encodings of i and interpret invalid codes as a rejecting machine). Define D_i(x) by actual simulation of M_i(x) for at most 2^{m} machine steps, m=|x|; accept iff the simulation halts accepting by that bound. The universal simulator may spend polynomial overhead in the bound and code length. A machine with eventual time 2^{o(m)} is simulated correctly on every sufficiently large m. In fact the same argument covers any eventually <=2^m clock, so no uniform subexp exponent is required.

For each i allocate capital 2^{-i}. Before i <= m+1 the account is inactive. Afterwards, at the next characteristic bit for x of length m, bet the entire account on bit 1 exactly when D_i(x)=1, and leave it unchanged otherwise. Every account is a nonnegative fair martingale, even if its decider is wrong. Use the sum d_C of all accounts; it has initial capital 1. For any language containing an infinite subset B in DTIME(2^{o(m)}), take a fixed actual decider code i for B. Potentially wrong early accepts due to timeout? A timeout always rejects, never accepts falsely; the exact simulator only accepts if the actual decider halts accepting. Thus every bet is correct, and all sufficiently late true B members cause bets. Infinite B gives infinitely many bets. That account doubles infinitely often and d_C succeeds.

At explicit characteristic prefix length N, largest word length m=O(log(N+2)), at most m+1 accounts activate, each simulation time (2^m+poly(m))^{O(1)} <= poly(N+2) with a fixed universal overhead. Compute all active accounts by replaying the prefix; their exact dyadic numerators have O(N+log(N+2)) bits, and the unactivated tail sums exactly to 2^{-(m+1)}. Thus d_C is one p-computable martingale, NOT a countable union of unrelated p-null sets. The blowup 2^m here is legal because the resource-bounded measure evaluates a characteristic prefix of roughly 2^m bits, not a single word of length m.

The crucial refinement over L1582's polynomial clock enumeration is that a single 2^m simulation budget captures *all* subexponential-time deterministic deciders eventually and gives one uniform fixed polynomial bound in N. This avoids assuming that a countable union of p-null sets with unbounded polynomial simulation exponents stays p-null.

## 2. Cofinal length occupancy

Define d_Z by accounts indexed m>=0, initial weights 2^{-(m+1)}. At length-m block, account m bets all on each zero, stopping forever after the block. Its final capital if the block is entirely zero is 2^{2^m-(m+1)}, otherwise zero. On any language missing infinitely many lengths, d_Z succeeds. Computability is explicit polynomial in N: replay all observed blocks, sum finite activated accounts and exact dormant tail. Exact dyadic numerator length O(N+log(N+2)); no need to materialize a future length block. Each account is fair, yielding one p-computable martingale.

The sum (d_C+d_Z)/2 is a p-martingale. If global p-measure(NP) is nonzero, no such martingale succeeds on every member of NP. Take L in NP on which this sum does not succeed. Since each summand is nonnegative, neither succeeds on L. Then L has an element at every sufficiently large length and no infinite deterministic subexp-decidable subset. We do not need effective knowledge of the L or the finite exceptional lengths.

## 3. From cofinal NP language to total unary search with any prescribed exponential exponent

Fix q>=1 and write m=n^{q+1}. Fix a genuine polynomial verifier V for L, with normalized polynomial-bounded path length. On unary n, g_q constructs the legal actual marked raw Cook–Levin formula for

    exists x of length m, exists valid path w: V(x,w)=1.

This is polynomial-time in n since q fixed and V has fixed polynomial clock. It is SAT for all sufficiently large n by length occupancy. Decode any genuine marked satisfying assignment to x,w, and independently verify both length and acceptance. The individual checked projection and polynomial compilation are the ordinary Cook–Levin interfaces used previously (not a novel physical native checker serialization here).

Suppose a fixed deterministic finder h of time <= 2^{C n^q} for some fixed C succeeds at infinitely many n. Define S as exactly the x returned by verified h on those n (reject invalid h outputs). S is infinite because n↦n^{q+1} is injective and unbounded. S⊆L. It is decidable on any string x length m: check whether m is a perfect (q+1)-st power; if not reject; if yes recover the unique n, run h on unary n, verify and decode its actual output, and accept iff decoded x matches the input. Clock overhead of g_q construction, path validation and projection is polynomial in n plus polynomial in h's output/runtime; on length m this is <=2^{O(m^{q/(q+1)})}=2^{o(m)}. No nonuniform lookup or future witness side information. Thus S is an infinite subexp-decidable subset of L, contradiction.

A single L works for all fixed q (different actual g_q). One must NOT say one g_q defeats every fixed polynomial exponential bound: its own brute-force witness space is bounded by a fixed polynomial in n. Each q-specific eventual lower bound is against all fixed constants C and all deterministic finders within that exponent class. For q=1 this already excludes every fixed A-iterate finder since A^r(n)=2^{o(n)}. The finitely many possible negative n can be patched with fixed satisfiable raws to obtain a truly total generator if desired, without changing eventual hardness.

Conversely, if IO-A-US (even restricted to cofinally SAT generators) holds, the assumed nonzero p-measure of NP would produce its q=1 counterexample, so p-measure(NP)=0.

## 4. Research consequence

C2007's exact original D independence under P!=NP + IO-A-US remains a valid separately conditional model construction. This theorem shows increasing allowed runtime from FP to the very large diagonal scale A does not evade the previously identified resource-bounded-measure objection. It strengthens the earlier L1582 realism test to every subexponential-resource model premise, and to fixed single-exponent exponential allowances across the relevant unary generators. It reinforces the case for pursuing premise restricted to actual proof-source instances or a different model approach rather than another global witness-speedup hypothesis.

An evidence-based next direction is the other half: does a **hard** total unary family supplied by a credible hardness conjecture yield an actual refuter-to-PV argument without postulating a global easy-witness premise? The present reduction produces ordinary hard witnesses, not the required full native SAT proof-refuter, and does not by itself answer that.

Primary previous literature: Lutz, *The Quantitative Structure of Exponential Time*, §12, https://jacklutz.com/=PAPERS/qset.pdf (nonzero p-measure of NP hypothesis); Mayordomo, *Almost every set in exponential time is P-bi-immune*, TCS 136 (1994), https://www.sciencedirect.com/science/article/pii/030439759400023C (prior measure/immunity setting); Hemaspaandra–Rothe–Wechsung, *Easy Sets and Hard Certificate Schemes*, https://arxiv.org/abs/cs/9907035 (classical IO/printability relationships). The extension above is a direct elementary martingale construction; we claim no broad literature novelty without further review. Lean checks finite fair splits, acceptance-only soundness and honest padding witness projection, not the asymptotic measure theorem. Python checks exact finite rational martingale sums and length decoding. No remote push.
