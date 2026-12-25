# X64 · Transcript changes and forced untagged lists

Cycle 64, X. Independent review of the alternating walk proposed by A, the PI's many-round extension and PI-87. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [D63](../D/cycle63.md), [X59b](cycle59.md). No separation premise. The second test deliberately changes v1 exactly as D63b specifies. The results concern common lists.

## X64a · Quantitative check

Use unary size parameter l, polynomially clocked randomized transducer, direct binary oracle A and at most r batches of parallel NP^A queries. Allow arbitrary direct queries between batches and in final processing. Write p≥2 for a common polynomial bound on the number of queries per batch, the length of a path checking any query, direct probes on the whole execution and number of proposed entries. The machines may be truncated to their batch and time bounds on all oracles.

Suppose A₀,…,A_T is a random sequence independent of the algorithm's coins, with conditional probability ≤δ of changing any specified address in one step given all past history. For fixed coins, let C_i count successive pairs on which the transcript through batch i differs, including direct probes up to that batch. Pad with empty batches. C₀=0. Then

    E C_i ≤ (p+1) E C_(i−1) + p + (p+1)Tpδ + 2Tp²δ.

Declare a boundary when the prefix through batch i−1 changes or any direct address on the old execution is touched. Its expected count is ≤E C_(i−1)+Tpδ. Away from boundaries the current query vector is unchanged even if direct probes are adaptive. Fix an accepting path for each old yes answer as a function of the past. A yes-to-no change forces a hit on a path probe by deterministic replay. Counting with multiplicity over the ≤p queries, expected such losses are ≤Tp²δ. Within any stretch without a boundary, the number of zero-to-one flips is at most p plus the number of losses. Charge one extra step per boundary for transcript changes themselves. Crucially the hit bound conditioned on the past is taken without further conditioning on absence of boundaries. The latter event could bias the choice of new addresses.

Final output changes have expectation at most E C_r+Tpδ by the same direct replay. Consequently their expected fraction is bounded by

    O((p+1)^(r+1) (1/T+p²δ)).

For T=floor(2^(b/3)), δ≤2^(1−b), b=Ω(l), this tends to zero exponentially if r log₂(p+1)≤b/6 eventually. In particular r=o(l/log l) qualifies, as does a sufficiently small positive constant multiple depending on the machine's polynomial and b/l. No count of possible answer vectors enters. A counterexample would require a walk satisfying the address bound where these transcript estimates fail.

**Generic matrix.** At l=n set b=n. Begin with the zero matrix. Overwrite a random row by ones, then a random column by zeros, alternating and sampling uniformly from the 2^n possibilities. Every time a row is written, the preceding all-zero column now has a unique one, in that row. No hitting list of columns can work. Every valid cover list must contain the new row. Dually after a column is written, only a hitting list containing the new column can work. This includes the very first step by taking any initial zero column. The old output contains the fresh address with probability ≤p/2^n. Hence even for an output of both lists with either required to work, mean success over t=1,…,T and coins and walk is exponentially small. Averaging after fixing coins this way does not choose an oracle depending on the actual coins.

## X64b · Relative native version

For each fixed integer B≥1 set l=m=m(q), N=3m^B. Use [D63b](../D/cycle63.md)'s reserved verifier and unit-cost oracle operation, disjoint tags and explicit answer format. Start with no reserved positives at this fresh length. At an odd step choose an unused b-bit answer seed uniformly. Set its answer stream on every currently positive N-word to a single verifying assignment for that word, terminated as in D63b. At an even step choose uniformly a previously unused reserved N-word F beginning 111, and add precisely one positive tag (F,a). Each address has conditional modification probability at most max(1/(2^b−T),1/(2^(N−3)−T)). The choice of a can depend on F and the old oracle. Each changed address contains F, which suffices for this bound.

**All-table evasion.** Before choosing a, run every valid m-bit table on F in the old oracle through (N+2)². Avoid each length-N assignment whose positive address on F is probed on any such path, and any length-N string actually emitted as a final answer. There are ≤2^m((N+2)²+1) exclusions, less than 2^N eventually. Choose any remaining a. Every old path replays and none verifies.

**Seed size.** Let K=floor(q/4), h=floor((log₂ q)/2), b=Kh=Ω(m). Use K+1 dispatch states and a shared writing routine indexed by nonempty binary suffixes of length ≤h. Doubling each address bit on tape one requires two states per suffix, O(√q) states. The final suffix state returns to the common rewind. A zero marker in the first cell of tape two precedes j unary ones. Starting at the next blank move left once and rewind over ones until the marker. Advance right into dispatch state zero. On each one advance and increment the state index. On blank at j<K write one, move right and jump to the writing routine for block j, keeping tape two stationary throughout that routine. At K proceed to the delimiter. Thus each block is independently encoded by one transition destination. No premature external output occurs. Rewind and dispatch across all blocks cost O(q²) steps. Prefix, delimiter, word copying and the continuation/data stream cost O(b+N). After seed generation the second tape is available for the oracle response. The input can wait at its left sentinel until copying. Pad with legal unreachable rows. The raw length is q+1+36q(ceil(log₂(q+2))+12) bits. The step count is o(N²). One-step address access uses the explicit change from v1 in D63b.

**Untagged output.** At every even step no list of programs covers all positives. The preceding odd-step program still solves every previously positive word because its answer streams have not changed. Any valid hitting list must include the new F. The old list does so with probability at most p/(2^(N−3)−T). At an odd step the new program rules out any hitting list. Except on the first step, the previous even-step F was missed by every program. For every valid program in the old output fix its old path on that F. A change in success requires a probe to the new seed along one of these paths. Verification on F cannot change at this step. The chance of any such probe is at most p(N+2)²/(2^b−T). The first step costs 1/T in the average. These bounds and X64a give exponentially small mean success even when both lists are allowed.

## Simultaneous oracle and scope

For both tasks there is a single oracle for which every randomized polynomial clock with o(l/log l) batches has arbitrarily late failure probability tending to one along its assigned stages. The opposite would give every oracle some such machine with success bounded away from zero eventually for an asserted task (including a choice of B). Enumerate clocks, machines, and B where needed, repeating them infinitely. Truncate batches at a small constant times l/log l for each polynomial bound. At each fresh target size choose a walk and time with coin-averaged success at most the mean, and freeze **all** relevant addresses, including those for every coin sequence, NP path, verifier and native table. This is finite because clocks and address lengths are bounded. Freeze whole length prefixes with zero defaults. The target tags grow beyond previous frozen addresses. For a global matrix promise use default zero matrices and finish freezing any partly touched matrix in full. Other diagonal tasks, if interleaved, may fix off-target fresh bits to zero before forcing their own finite transcript. A disjoint block can diagonalize against deterministic polynomial time as in D63b, giving P^A ≠ NP^A. Truncation and Markov's inequality also exclude a zero-error generator with polynomial expected time and o(l/log l) expected batches at every large length. A large constant time cutoff and the same batch cutoff would preserve positive success.

This is compatible with adaptive randomized expected polynomial NP-oracle generation in X59b. It rules out a generic relativizing improvement to the stated small round budget. It gives no proof concerning ordinary v1 or FP selectors. The next test is to exploit a specific property of the ordinary verifier absent in the relative extension.

**Finite control.** The following Python 3 enumeration checks the loss accounting for length-six runs of two-bit answer vectors and arbitrary boundaries. Expected count 131072. It does not test the asymptotic oracle separation.

```python
from itertools import product
count=0
for s in product(range(4),repeat=6):
    for g in product((0,1),repeat=5):
        changes=sum(a!=b for a,b in zip(s,s[1:]))
        drops=sum((x&~y).bit_count() for x,y,z in zip(s,s[1:],g) if not z)
        assert changes<=sum(g)+2*(sum(g)+1)+2*drops
        count+=1
print(count)
```
