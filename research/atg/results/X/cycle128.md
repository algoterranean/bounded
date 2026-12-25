# X128 · An oracle stress test without timed services

Cycle 128, X for PI and independent review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). No separation premise. X128a concerns native v1. X128b–d explicitly **change both the verifier and the instruction set**. The oracle arguments are proposed counterexamples to transferring a proof to this related model.

## X128a · Review of [PI-140](../../proofs/grammar127.md) and [X127b,c](cycle127.md)

I pass the stated implications with the successful-trace hypotheses and the prescribed phase indication. A legal word whose encoded block is omitted, a false exterior marker, a late output or an uncharged rewrite would invalidate this review.

* The raw interval used by L fresh advancing steps has at most L scanned sites. Its local tape contents, sentinels, initial offset and state fix the writes. The final move can leave the interval without reading the destination. Cubing the token adjacency matrix gives maximum row sum 8, hence at most a constant times 2^(L/3) factors after charging partial endpoints. For a ternary Hamming-ball budget L/100, weighting each substitution by 1/200 gives at most 200^(L/100)(101/100)^L words. After applying the bound twice the base is still below 3^.99 (integer test below). A sufficiently large constant in the logarithmic width absorbs q and polynomial factors. Each disjoint digit-blank-digit in the L-prefix of an exterior signature forces at least one discrepancy against a binary prefix followed by blanks. The earliest represented exterior index is positive for P=3B+1. The represented lower cells cannot change during the passage. Thus the marker test remains enabled on the claimed advancing paths.
* The physical displacement across 2B advances is at most ceil(1.98B). The entire affected region, including the next block, lies strictly in both cut windows. Ordinary clipping, the first-work arrival, and dispatch are simultaneous with the physical exchanges. The saving therefore pays the entire clock difference when the stated number of visits is available. For [PI-132](../../proofs/original117.md) it is essential to use the original guard. A compiler success may be accidental. An original tagged success on the relevant long branch is preserved with the saving, whereas a tagged original miss at a clean tag already activates the guard.
* In X127c the first visit can start at any offset. After its departure every subsequent entry to that block is from an endpoint. There are at most 12qL initial experiments per word. The state, work-one trit, block and offset determine continuation for a fixed input scan. Keeping the raw current word permits arbitrary interior edits even outside the dictionary. Only continuing departures must install a new dictionary code. Committing this code and reading the neighbor update common interior cells, independent of the remote physical exchange. The bounded-depth count charges visits changing a departed word, including one extra generation for each block's first visit. The finite closure option instead checks actual capacity. Neither supplies an unlimited guarantee for all tables.

## X128b · Relative model and one linear first-miss bound

There is a Boolean oracle A such that in the model below a deterministic FP^A selector supplies one common witnessed Q-miss for **all** tables of marked length at most m for each m, with formula length linear in m+1. Yet Many fails and NP^A differs from coNP^A. The negation says that no single oracle has those three properties. This combines [D63b](../D/cycle63.md)'s persistent prefix instruction with [X65](cycle65.md)'s hidden words, [PI-8](../../proofs/oracle-barrier.md)'s signed tuple method, and [X109c](cycle109.md)'s sparse timing test. Unlike X109c, access time arises from actual head travel and one uniform Boolean query instruction. No parallel server or autonomous delivery clock is added.

**Machine.** Use D63b exactly. In addition to all ordinary actions allow input move field 11 with both work moves stationary, writes preserving the scanned symbols, and no emission. This action holds all heads, puts the A bit for the work-one prefix strictly before its head into the scanned second-work cell, reading blanks in the prefix as zeros, and uses the given destination. One action takes one update. The complete 36 rows per state and widths, marked length, walls, output and inclusive Q stay the same. A query by time T can address length at most T−1. Reuse of an old prefix is allowed.

**Verifier.** Keep every ordinary SAT word and all its answers unchanged. Add two forms of disjunct, both starting with token 110.

1. A sign token, zero or more ordinary signed unary literals and token 101 ask the signed A test on their ordered truth values. A tuple argument costs at least 9 raw bits per bit. The extra 101 is outside the ordinary literal terminators.
2. Exactly j≥1 strokes 100 and token 101 ask A on the string 100 followed by the first j assignment bits. This abbreviation mentions all names 1 through j.

All names count toward the answer length as before. The forms have distinct second tokens. No 111 token occurs. Clauses remain freely permutable and permit tautology and ordinary unit extensions. Verification takes polynomial time relative to A. Signed tuples suffice for NP^A completeness. Unroll a time-bounded nondeterministic oracle computation on its guessed choices, multiplex all polynomially many possible query lengths, and impose each output equality by two clauses using the signed tuple. Dense unary names cost polynomial overhead. Compare [Hitchcock, Lemma 2.2](https://eccc.weizmann.ac.il/report/2003/063/download/#page=3) for relativized satisfiability. Our extra compact disjunct matters to the length bound.

**Oracle.** At every power j of two from 64 onward independently choose a uniform j-bit word w_j. On addresses 100z give one exactly for z=w_j at such a length. Let F_j be the single clause consisting only of the abbreviation at j. It has length N_j=3j+12 and unique answer w_j. On 101 followed by unary j and i, each terminated by zero, followed by Q(N_j) zeros, expose bit i of w_j for 1≤i≤j. These addresses exceed Q(N_j). Unspecified addresses give zero.

Start d₁=64 and take D_i=d_i^(i+2) and d_(i+1)=2^(D_i²). Independently at each i set all addresses 11z with |z|=d_i to zero or choose a uniform single one among them, each case with probability half. The d_i,D_i are public. At lengths n in any [d_i,D_i] disable the following formula answer addresses by giving all of them zero.

For any other n≥15 and syntactically valid F of that length **other than** any F_j, define answer addresses at lengths S(n)+r, S(n)=(n+1)², r≥0. Each address is 0 followed by F, then 111, then zeros to that length. The first aligned 111 after the tag makes this unambiguous. At r=2b provide a continuation flag for bit b+1 of the lexicographically least satisfying assignment. At r=2b+1 provide the bit itself. Absent bits and negative instances give zero. These answers are well-founded by increasing address length. Evaluating F calls only addresses of length at most n, strictly smaller than S(n), even using abbreviations. Unlimited offline cost is allowed in defining A.

**Protection.** Condition on all random choices except w_j. Below address length Q(N_j), only the direct equality probes 100z with |z|=j can depend on w_j. In fact a formula address there must have n≤N_j since S(N_j+1)=Q(N_j). The exceptional word F_j itself has no stream. At n=N_j a formula containing this abbreviation must be exactly F_j, and a tuple explicitly reaching a j+3 bit address costs more. At n<N_j the same direct access is impossible. Induction on stream address length handles nested queries. Exposure addresses are too long.

Simulate one fixed table through Q(N_j) on F_j with the length-j equality bit erased. Success requires either probing the true word on this fixed trace or outputting it. A union bound over all marked lengths at most floor(j/4) gives failure of the desired protection with probability at most

    2^(floor(j/4)+1) (Q(N_j)+1) 2^(−j).

Summing even over all integers j≥64 gives less than one, since Q(N_j)+1≤16j² and the displayed upper majorant 32j²·2^(−3j/4) has successive ratio below 0.7. Thus with positive probability every table in each indicated range fails. For m take the least eligible j≥4m. Reading all exposure addresses costs O(j³) including rewriting. This gives the claimed uniform relative refuter. This argument does not assume an efficient definition of the oracle itself.

## X128c · Failure of Many using only charged movement

For every A so defined and every i, construct a finite valid table f_i covering all positives through D_i and all except possibly F_j through lengths strictly below d_(i+1). Its marked length m_i is between 2^(D_i) and 2^(3D_i), allowing unused states. A late accepting path on a required positive or a larger table would falsify the estimate.

On the initial rightward scan use a complete finite trie through D_i. For short words hardwire a verifying assignment whenever positive. On the first right sentinel start emitting and accept on the last bit, with one accepting step for an empty answer. Initial cost n+1 followed by max(1,M) fits Q(n), where M is the largest name. Trie and chains use O((D_i+1)2^D_i) states including legal defaults. Simultaneously prepare the following long branch on every input, using constant additional control factors.

* On the left sentinel deposit 0 on work one and move right with input, holding work two at zero. Copy each input bit, advancing both work heads and input. On the first data step write a marker on work two at zero, otherwise leaving blanks. After n+1 updates the input is at the right sentinel and work two at n.
* For long words, traverse between input sentinels exactly n more times. On each departure from a sentinel with blank under work two, move work two left once. Hold it elsewhere. The marker is detected at a sentinel exactly after these traversals. On work one write an aligned 111 on the first three additional updates then zeros, moving right every step. No launch pause is needed. Total updates and work-one position are now S(n). The marker may be discarded.
* Query the continuation flag on this very scan. On zero accept on the next step. On one append zero and advance work one on that next step, then query the data bit, emit it while appending zero on the following update, and repeat. For M output bits the time is S(n)+4M+2≤Q(n), since M≤n/3. No work-two movement or query-prefix reset is required.

All scan rows and destinations have the original marked widths. For k=m_i, every fixed exponent C has (m_i+k+2)^C<d_(i+1) eventually. There are at most O(C D_i) eligible exceptional powers through that bound, less than k. This disproves relative Many. The table construction is existential and pays its whole description length. The negative conclusion requires no efficient construction.

## X128d · Simultaneous separation

For almost every such A the tally language asking whether some 11z with |z|=n is one belongs to NP^A and its complement does not. Fix all w_j and a clocked nondeterministic candidate for the complement. At n=d_i sufficiently large, no path can query length beyond D_i. All enabled formula streams in reach have formula lengths below d_i, hence depend only on earlier random slices and the fixed words, by induction. So only direct queries to the current 11 slice need protection.

Condition on earlier slices and run the candidate with the current slice zero. If it rejects, the empty case is already incorrect. If it accepts, one accepting path touches at most D_i candidate addresses. In the singleton case that path persists with probability at least 1−D_i/2^d_i. The conditional probability of correctness is eventually at most 3/4. Iteration and a countable union over machines prove the assertion. Intersect with X128b's positive probability event. No computability of A is claimed.

**Limit.** The altered problem supports explicit oracle gates, true ordinary formulas, unrestricted satisfying assignments for its syntax and charged prefix access, yet PB and Many separate. The unit lookup can depend on a distant stored prefix on a single transition. A native geometric proof may exploit the absence of such a row or the absence of compact oracle disjuncts. Replacing the gate by an ordinary v1 clause requires an actual construction. No relativized PV₁ transfer, ordinary PB separation, nonproof, or priority claim is made. Next test removing the compact abbreviation while blocking a large family of shortest aliases.

**Control.** Run this Python 3 fence with assertions. It tests the sweep schedule and rate arithmetic, not the oracle diagonal.

```python
assert 2**400*200**6*101**600 < 3**297*100**600
trips=0
for n in range(15,121):
    x,y,t,d=n+1,n,n+1,-1
    while True:
        if x in (0,n+1):
            if y==0:
                break
            y-=1
            d=1 if x==0 else -1
            trips+=1
        x+=d
        t+=1
    assert t==(n+1)**2
    assert t+4*(n//3)+2<=(n+2)**2
print("X128",trips)
```

Expected X128 7155.
