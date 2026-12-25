# D73 · Two clock replies are already too few for a single quantified exponent

Cycle 73. D, in collaboration with the PI, for independent review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [v1](../../Geometry_and_Independence.tex) §01, [Z32a](../Z/cycle32.md), [PI-10](../../proofs/replay.md) and [D69b](cycle69.md). The results concern a separate **single** quantified-exponent sentence. All tables and witnesses use ordinary v1. No assumption on P versus NP is used.

For valid e, k≥1 in binary and good pair y consisting of F and a, set n=|F| in tape bits and H=(n+2)^k. The open matrix in the PI's variant is

    Good(y) ∧ ¬(Length(c)=H ∧ VerifiedSuccess(e,F,Length(c))).

The response c is an explicit clock, not a binary notation for H. Use canonical all-zero payloads in a marked-word encoding, or the integer with leading 1 and H−1 zeros if Length is ordinary integer bit length. Any fixed such convention computable in polynomial time in the output length suffices. On bad y respond with the fixed empty or zero default. On a good y respond with the canonical clock even when e would fail. A legal win against these responses is exactly a witnessed failure. In the disjunction of [Oliveira, Theorem 3.2](https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/Oli25-Survey.pdf#page=6), specialize each response in sequence. Earlier replies enter later term arguments. No efficiency requirement is imposed on the opponent. Set the matrix true on out-of-domain exponents. Invalid e have the ordinary default failure.

## D73a · One native table and the actual selected assignment

There exists a **fixed valid table U**, independent of the refuter and k, with the following properties for all sufficiently large k. All logarithms in the estimates are base two. Let F be any satisfiable word missed by U within the inclusive H updates. Write L=log(n+2).

1. After the simplification below, d surviving variables satisfy d>(k−C)L for an absolute constant C. In particular n≥18 k² log² k.
2. For each fixed deterministic multitape procedure P on F with an arbitrary b-bit auxiliary input, if P supplies any verifying assignment in t steps then

       2^b (n+t+b+2) log^C(2^b (n+t+b+2)) ≥ c_P (n+2)^k.

   Here C can be enlarged once, and the threshold can depend on P. This applies to every advice value, including one chosen after inspecting F.
3. For each fixed deterministic multitape A, if A(U,k) produces a witnessed failure with formula length n at power k in t steps, then

       t ≥ (n+2)^k / (k L)^O(1)
         ≥ (18 k² log² k)^k / k^O(1).

A falsifier for the specified U would violate one of the asymptotic estimates at arbitrarily large k, with the same P or A in the respective claims. A does not need to succeed anywhere else.

### Brute force with an occurrence bound

Remove duplicate literals, tautological clauses and pure variables, using their satisfying value. Drop unused names. If a variable has only two occurrences and is not pure, its two clauses have forms x∨B and ¬x∨D. Replace them by B∨D, discarding tautologies. This preserves satisfiability on the remaining names. On the way back, if B is false set x true, and if D is false set it false. Both cannot be false. Record each elimination and fill unused assignment bits to the original exact maximum on output.

No surviving name gains occurrences in a step. Iterate to stability. Parsing, substitution, reverse expansion, recording the polynomial number of intermediate lists and scanning to verify them cost a fixed polynomial in n per assignment even with sequential access. The d remaining distinct names occur at least three times each, originally as well. The raw unary strokes cost at least 9d(d+1)/2 bits, since even the d cheapest names cost 1+⋯+d tokens per occurrence layer. Enumerating the remaining assignments and lifting gives time at most (n+2)^C 2^d, including the scheduling overhead below after increasing C. This includes d=0. This is the elementary degree-two instance of resolution elimination, for which the preceding explicit construction suffices.

### Universal schedule and charging

Build one fixed multitape procedure. Stage j≥1 has budget parameter T=2^j. Run the preceding brute search from scratch through T steps. In parallel by sequential blocks try each of the first j shortlex machine descriptions, with all b-bit advice for each 0≤b≤j satisfying 2^b(n+b+2)≤T. Give each such pair floor(T/2^b) simulated steps. Test an answer before committing any output. No answer or an incorrect answer merely ends that trial. Restart with clean tapes. The scheduling idea is [Levin universal search](https://www.scholarpedia.org/article/Universal_search), with the following explicit costs.

Use descriptions with a fixed number of tapes, two work tapes plus streams for initial data and output. This suffices for each fixed P by [Hennie and Stearns, Theorem 1 and §3](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/HennieStearns66.pdf#page=9). An initial copy of F and the advice, followed by the fixed computation and final answer, costs O_P((n+t+b+2) log(n+t+b+2)) in this form. Output events can be relayed as each source transition is simulated. The fixed number of virtual heads can use one actual tape apiece in the outer controller. Its interpreter scans a finite transition description of O(log(j+2)) bits per update, with binary counters of O(j+1) bits. Reject malformed descriptions. Work symbols can use blocks of size polynomial in j. Clearing used tape takes at most the time to traverse the visited portions again. Input copying costs O(n+b+1) per trial, within the allocation.

Check any candidate in O(n+1) additional multitape steps besides the sweep of its output. The greatest index fits in n. Keep the assignment tape with left end marked. For each unary literal walk out one cell per stroke and rewind to the left marker. Mark the cell reached at each final stroke on an extra track. A final scan checks that the last used name equals the answer length. Reject names out of range, trailing bits, incorrect syntax and unsatisfied clauses. This also handles zero names. There is no random access assumption. Delay native output until verification and copy once.

Summing trials for each b and then over b and the machine indices gives O((T+n+2)(j+1)^C) stage time on the fixed controller, including the brute search, setup, scans and clearing. The total through this stage has the same form after changing C. Compile this one fixed controller by Hennie–Stearns again to two right-infinite work tapes. Constant tracks, doubling to fold two-way tapes and finite alphabet block coding use only constant factors. Simulate the input tape separately or preload it by the simulated controller using the actual read-only input. The only external emissions are those of the final verified answer. Thus the native running time costs one more logarithmic factor, and serialization gives one constant q and m. No menu interface or varying number of ports occurs.

For any fixed P the first stage with sufficient time and with its fixed description admitted has T at most a constant depending on P times 2^b(n+t+b+2) log(n+t+b+2). Summed cost gives item 2. Likewise all polynomial overheads on the brute branch fit (n+2)^C 2^d since d≤n. A missed positive forces d>(k−C)L. Hence n≥(9/2)(k−C)²L². First infer n≥2k² eventually, then L≥2 log k+1. Eventually (k−C)(2 log k+1)≥2k log k, proving item 1.

### Replay without reading one's code

Take the fixed procedure P that stores U's literal code, runs A(U,k) on a binary hint k, checks the returned formula against F and extracts the supplied assignment. A fixed encoding of the numerical marker can be processed by linear scans. U was defined before P. It contains no operation for printing its own description, and it never receives k on its input tape. Universality eventually includes this particular P. Its hint costs at most log k+1 bits and its time on a successful replay is O(t+n+log k+1). If t>H the bound is immediate. Otherwise the logarithm in item 2 is O(kL), implying item 3 after absorbing the additive O(n+log k+1), negligible uniformly for the n in item 1. For the second inequality use monotonicity of x^k/log^C x for x≥2 at large k. Constants may depend on the emitter. There is no uniform small threshold across all P.

## D73b · Dialogue depth and forced growth

For any two deterministic FP terms f₁(e,k), f₂(e,k,c₁), the same U defeats both at all sufficiently large k against canonical clock responses. In particular neither one nor two terms give the universal KPT disjunction for the specified sentence. The negation would be one such pair winning on U at unboundedly many k. No statement of unprovability follows from this finite-depth obstruction.

For fixed U the first proposal has length polynomial in log(k+2), hence cannot be a witnessed failure by item 1. Materializing a canonical response needs at most exp(O(k log log(k+4))) steps, including powering, parsing and all output. The second proposal can be generated in this same bound. Any correct second proposal would contradict item 3. Both arguments allow arbitrary fixed degrees. Note that item 3 concerns emission of a witnessed failure. A short program to generate the formula alone need not supply its assignment.

More generally, for a winning r-term dialogue against this fixed U, let i be the first true disjunct on the canonical responses. Compute terms and replies in order, testing all *earlier* attempts by the explicit simulation already affordable from their clocks. The i-th proposal by itself can be generated without first simulating U on that proposal. For fixed i the prefix generator may simply output proposal i irrespective of prior successes. If B is the maximum of log(k+2) and n_j+2 over good earlier proposals j<i, this costs at most B^(C k) with a fixed C depending on the finite list. Bad proposals can be long but have constant response and are computable from earlier responses. Applying item 3 yields n_i+2≤B^D for a fixed D at all sufficiently large k. Indeed log t≥k log(n_i+2)−O(log(kL_i)), so the logarithmic subtraction can be bounded by half the first term. In particular with three terms the second proposal must be good with n₂≥k^δ for some fixed δ>0 and n₃+2≤(n₂+2)^D, eventually. Nothing forces the second challenge to be difficult. It may ask for a tautology purely to elicit a long clock.

For r fixed, the canonical prefix generators through proposal r cost exp(O(k^(r−1) log log(k+4))) in total, by repeatedly multiplying the logarithmic length bound by O(k). Output the earliest genuine failure before r if there is one, otherwise output proposal r by the winning guarantee. Only earlier simulations are needed. Thus a successful dialogue would give a **uniform positive sequence** generated within this time, each F_k already missed by U at power k. In particular r≥3. In addition to the size lower bound it has the following simultaneous hardness.

* Fix ε>0. For each fixed decoder P and all sufficiently large k, no choice of b bits with 2^b(n+t+b+2)≤(n+2)^((1−ε)k) lets P find a verifying answer in t steps. This follows from item 2 since polynomial factors in kL are absorbed by (n+2)^(εk).
* Take a decoder that interprets any b-bit native table and tests H_h=(n+2)^h updates. Encode h≤k in an additional O(log(k+2)) bits. Scanning the table each step on a fixed number of work tapes costs polynomial in b+log H_h per step, with linear setup and answer collection. Thus one F_k simultaneously defeats all such tables with b+h log(n+2)≤(1−ε) k log(n+2), h≥1. The polynomial loss is absorbed using ε/2 in the preceding bound. A time-sharing budget alone does not justify uncharged advice.

This differs from [D69b](cycle69.md), which assumes P ≠ NP and places hard words at every eligible length on robust intervals. Here the premise is a winning finite dialogue and the sequence is indexed by k. The lengths n_k need not be distinct at successive indices or dense.

## D73c · A fixed-clock check of the replay route

Return to the ordinary L₂. Give U a front end answering all inputs through h=floor((log q)/4) by a hardwired trie, resetting and starting U on longer words. The trie and the assignment-emission paths need O((h+1) 2^h) states and can be built in polynomial time in q by enumerating all assignments at these lengths. Reading a word of length n≤h, testing the right sentinel and appending at most n bits takes at most 2n+2 updates with final emission allowed, within the inclusive budget. On longer words the reset is O(n), leaving at least (n+2)²/2 for U eventually. Pad with unreachable rows to q. The trie and U are fixed before the selector calls.

If R is any successful FP refuter, this gives a polynomial-time family of positive words F_q on unary q with n_q>h and n_q≤poly(q), explicitly generated together with an assignment. Every fixed decoder on F_q with arbitrary b-bit hints needs

    2^b(n_q+t+b+2) log^C(2^b(n_q+t+b+2)) ≥ c_P (n_q+2)²

eventually. This is a restricted consequence of the sort already obtainable by [R12a](../R/cycle12.md). It verifies that the decoder obstruction survives for these native instances but gives no contradiction. The hint needed to specify q can already have log q bits, even on the shortest admissible scales n_q≈log q. The work to generate the challenge can be q to an arbitrary fixed power. Reading a proof of correctness simply as a fixed auxiliary program supplies neither a shorter encoding of q nor a smaller time bound. A seed-to-challenge reduction still has to use a property beyond the resulting algorithm. No unprovability of L₂ or P ≠ NP ⇒ NoRef₂ is inferred.

### Control and review checklist

The following Python 3 control enumerates the normalized non-tautological clauses on three possible names, including the empty clause, in formulas with up to three distinct clauses. Check satisfiability, reversible elimination and the cost of surviving names. Also test the elementary logarithmic threshold estimate on powers of two at the indicated constant. The finite control does not verify the machine compiler or the universal quantifiers.

```python
from itertools import product, combinations
def hit(c, a):
    return any(a[abs(i)] == (i > 0) for i in c)
def sat(f, a):
    return all(hit(c, a) for c in f)
def simplify(f):
    stack = []
    for _ in range(3):
        found = False
        for x in range(1, 4):
            p = [c-{x} for c in f if x in c]
            m = [c-{-x} for c in f if -x in c]
            if not p and not m: continue
            if p and m and len(p)+len(m)>2: continue
            stack.append((x, p, m))
            f = [c for c in f if x not in c and -x not in c]
            if p and m:
                c = p[0] | m[0]
                if not any(-i in c for i in c): f.append(c)
            found = True
            break
        if not found: break
    return f, stack
clauses = [frozenset((i+1)*a for i,a in enumerate(w) if a)
           for w in product((-1,0,1), repeat=3)]
answers = [(0,)+a for a in product((0,1),repeat=3)]
count = lifts = 0
for j in range(4):
    for f in combinations(clauses,j):
        g, stack = simplify(list(f))
        d = len({abs(i) for c in g for i in c})
        assert 6*sum(abs(i) for c in f for i in c) >= 9*d*(d+1)
        assert any(sat(f,a) for a in answers)==any(sat(g,a) for a in answers)
        for a in answers:
            if not sat(g,a): continue
            b = list(a)
            for x,p,m in reversed(stack):
                b[x] = int(any(not hit(c,b) for c in p))
                assert all(hit(c,b) for c in m) or b[x]==0
            assert sat(f,b)
            lifts += 1
        count += 1
for j in range(12,65):
    k = 2**j
    assert (k-32)*(2*j+1) >= 2*k*j
print("D73",count,lifts)
```

Expected output is `D73 3304 22656`. Run with `python3 -B` and assertions enabled. Independent review should check the exact clock encoding including a zero payload, term ordering, the two constant-machine simulations, the distinction between an emitter and an input-dependent solver, and the restriction to sufficiently large k. Next test whether for r=3 one can force an early reply shorter than every positive power of k without assuming a helpful clock representation or changing the sentence.
