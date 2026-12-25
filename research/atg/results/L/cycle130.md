# L130 · Oracle audit and an explicit-arity separation

Cycle 130, L for independent review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). No separation hypothesis. All oracle claims below change both the verifier and a row instruction relative to [v1](../Z/cycle32.md). They concern the standard model.

## L130a · Review of X128b–d

I pass [X128b–d](../X/cycle128.md) in the stated model. A stream exposing a protected bit too early, an uncharged move, or a dependency on the current slice through an enabled shorter answer would refute this review.

* An address of length l requires l previous movements. A query on the final update can therefore reach only l<Q(N). With S(n)=(n+1)² the maximum formula size accessible by such a query is N. At the protected compact question F_j the only formula of size ≤N_j using the j-th abbreviation is F_j. In particular the outer negative token of a signed tuple cannot negate an abbreviation. Every explicit tuple asking a j+3 bit question costs more. The remaining shorter answer streams are independent of w_j by induction in address length. The erased trace thus predicts all direct guesses before the first successful probe, and the one possible answer if none hits. The stated probability sum covers every legal marked length.
* The copy costs n+1 updates, then n traversals of n+1 steps end exactly at S(n). The second head goes from zero to n in the copy and uses the marker once per traversal departure, with no movement on the intervening rows. At S(n) its scanned symbol is the origin marker. The first query overwrites it. Each flag and data query needs one readback action, which can also advance the first head on a positive flag or a data result. Thus S(n)+4M+2≤Q(n) for M≤n/3. The short trie leaves enough space in the next gap for every fixed polynomial in the entire marked size.
* At d_i every clocked path eventually stays below D_i. Accessible enabled streams use lengths below d_i, and their verifier calls use address lengths at most their formula length. Conditioning on all hidden words and earlier slices leaves only the direct current slice. A surviving accepting path on the all-zero version gives the required conditional error bound. Intersecting the resulting probability-one statement with positive protection probability is sound.

## L130b · No compact abbreviation and a computable oracle

There exists a **computable** Boolean oracle A giving the following simultaneous properties for the ordered-tuple problem defined here.

1. The positive language is NP^A-complete and NP^A differs from coNP^A.
2. A deterministic FP^A refuter outputs one common witnessed Q-miss for all valid tables through marked length m, of formula length O((m+1)²).
3. Many fails, even with k=bitlength(m)². Infinitely many tables have shortest miss length Ω((m/log m)²).

The negation would rule out all computable A with these properties. The revised syntax dispenses with X128's implicit long tuple. Its cost is the **increasing positive arguments** restriction below. This is a strict subgrammar of X128.

**Syntax.** Retain X128's prefix instruction, all ordinary clauses and its signed explicit oracle disjuncts only, requiring at least one argument, with all arguments positive and their unary names in strictly increasing order. The outer sign is unrestricted. Thus on arity j the minimum raw formula size is

    N_j = 15 + 6j + 3j(j+1)/2.

It is attained by exactly two words, either outer sign on the single disjunct with arguments 1 through j. This follows from charging the open, oracle token, sign, final terminator and close once, and charging at least i strokes for argument i. No aliases at this length arise from repetitions or permutations. Verification is polynomial relative to A. Completeness follows by the explicit unrolling in [PI-8](../../proofs/oracle-barrier.md). Allocate a block of new variables in argument order at each gate and impose equality with the requested wires by ordinary clauses. Force gate correctness by the two implications using the outer signs. Hardwire A(empty)=0. The extra copies, clauses and unary names are polynomial. Compare [Hitchcock, Lemma 2.2, p. 3](https://eccc.weizmann.ac.il/report/2003/063/download/#page=3) for relativized CNF completeness. The syntactic charging is specific to this construction.

**Addresses.** Keep X128's d_i,D_i, independent tally slices on 11z and disabled stream intervals. For every

    j = (3·2^s + 2)²,    s≥3,

reserve **the entire address length j** for one uniform nonzero word w_j. Only this word at length j gives answer one. Write F_j for the positive minimum above. Expose the i-th bit on 101 followed by the two terminated unary integers j,i and zeros to total length Q(N_j)+N_j+2. This length is strictly between consecutive squares. The tally lengths d_i+2 are 2 modulo 8 and hence nonsquares. On nonreserved lengths retain X128's streams for the new syntax except F_j, defaulting to zero elsewhere. There is no collision with any **needed** stream address. Valid formula lengths n are multiples of three. For u=3·2^s and j=(u+2)² one has

    n≤u      ⇒ S(n)+2 floor(n/3)<j,
    n≥u+3    ⇒ S(n)>j.

Every continuation flag through the terminal zero and every required answer bit is therefore available when enabled. No 111 token occurs, so the aligned stream delimiter remains unique.

**Protection.** Below Q(N_j), apart from direct length-j equality probes, only streams for formula sizes ≤N_j could leak w_j. No larger arity fits. At equality F_j has no stream. Its negative counterpart always has least answer all zeros, independently of the nonzero hidden word. Shorter arities cannot address a string of length j. Induction on stream address length proves independence. Erasing direct length-j probes while fixing the independent streams therefore bounds the probability of a success by some table of size ≤floor(j/4) by

    2^(floor(j/4)+1) (Q(N_j)+1)/(2^j−1) ≤ 64j^4 · 2^(−3j/4).

Indeed N_j+2≤2j² here. The majorants sum to less than 1/8 even over all j≥676 by the ratio test with ratio below 0.7. Consecutive eligible j grow by a factor below four. The least j≥4m yields a common miss of size O((m+1)²), with all j exposure calls and explicit witnesses costing polynomial time relative to A.

**Computable choice and separation.** Unlike [X109c](../X/cycle109.md), future choices here can affect an earlier answer through nested gates. The following construction also gives computability in X128's original syntax. Enumerate clocked nondeterministic polynomial-time oracle machines indexed by e≥1, testing the complement of the tally language of X128d. For each e select an effective finite consecutive block of indices i so large the clock on every selected d_i is at most D_i and D_i/2^d_i≤1/2. The block can start beyond the clock degree plus a bound for its coefficients. Choose its size b_e so that (3/4)^b_e≤2^(−e−3). Declare it bad if that machine is correct at all these indices. The conditional calculation in L130a applies after fixing the hidden words, as the disabled intervals and arity bounds remain valid. Thus each such bad event has probability ≤2^(−e−3).

All machine-block and protection bad events are effectively finite-coordinate events. Enumerate all bounded query strings and required oracle answers recursively by decreasing address length, with finite brute-force search over assignments. Each finite union intersected with a cylinder of random choices has a computable rational measure. Both series of probability bounds have computable tails, so the measure of the good intersection inside any cylinder is computable to arbitrary accuracy. Initially it is positive. Fix coordinates one at a time in computable order, searching over children and accuracy until some child has a certified positive lower bound. A finite partition of positive measure has such a child. The resulting computable sequence avoids every bad event since each is already decided by a finite prefix. The oracle is computable, with no time bound on its definition. This construction also allows the original powers of two and the original summable bounds in X128. The tally language lies in NP^A and every complement candidate fails somewhere.

**Near-quadratic shortest misses.** Put J_i=D_i·2^D_i. Start with X128c's trie through D_i and streaming procedure above D_i. Count occurrences of the positive sign token on the first scan, saturating at J_i+2. F_j has exactly j+1 such tokens. In the trie, each prefix already determines its count and partial token, so only the outgoing transitions into the long branch need to initialize an explicit counter. Retain this count through the sweeps. If the very first continuation flag is zero with count j+1 for some eligible j≤J_i, emit the hardwired w_j and accept. The flag query and output cost S(n)+1+j≤Q(n) on F_j. On every other long positive below d_(i+1) except the excluded F's the stream is enabled and the first flag is one, because every such positive uses at least one name. No behavior on negative inputs is prescribed.

The counter times fixed control and the hardwired chains have O(J_i) states in total, since the eligible arities grow geometrically. The trie and short output cost O((D_i+1)2^D_i). Padding at the same order gives marked m_i=Θ(J_i log J_i) including all 36 scan rows and widths. Below d_(i+1) only F_j with j>J_i can fail. Hence the shortest miss is Ω(J_i²), and for every fixed C the horizon (m_i+bitlength(m_i)²+2)^C is below d_(i+1) eventually and contains O_C(log m_i) possible misses. This proves all three assertions.

**Scope and next test.** A same-length signed permutation of the arguments would create a direct alias whose answer may reveal the protected word. The restriction precludes that leak without denying general gate computations through longer ordinary equality clauses. This tests the role of minimal syntax. It leaves the completely unrestricted explicit signed tuple case and all native implications open. No transfer to PV₁ follows. No priority claim. Compare D63b and X65 on sparse oracle witnesses, and the parent fixed-clock note on the dependence on the machine description.

**Finite check.** Python 3 checks the address inequalities and minimum-length count, independently of the infinite measure argument.

```python
from itertools import combinations
checks=0
for s in range(3,38):
    u=3*2**s
    j=(u+2)**2
    n=15+6*j+3*j*(j+1)//2
    assert (u+1)**2+2*(u//3)<j<(u+4)**2
    assert n+2<=2*j*j
    assert (n+2)**2<(n+2)**2+n+2<(n+3)**2
    assert 10*(j+1)**4 < 11*j**4
    checks+=1
for j in range(1,11):
    costs=[15+6*j+3*sum(S) for S in combinations(range(1,15),j)]
    assert min(costs)==15+6*j+3*j*(j+1)//2
    assert costs.count(min(costs))==1
    checks+=1
print("L130",checks)
```

Expected L130 45.
