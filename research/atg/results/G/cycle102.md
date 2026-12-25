# G102 · Repacking two tapes for genuine errors

G, Cycle 102. External review and proposed proof for independent audit. Keep whole marked v1, all satisfying answers, uncapped choices, final update at (N+2)². No internal verification claim for the repacking argument.

## G102a · Correction to [R100](../R/cycle100.md) and review of [E100](../E/cycle100.md)

R100b needs a correction. Append (x₁ ∨ ¬x₁ ∨ x₃) to the positive unit on x₂. The nonempty core has maximum 2, the original has maximum 3 and the erased material frees **two** names. The same operation with fresh names works on arbitrarily large cores, including a missed core whenever one exists. Retain the original maximum on a separate track, trim on entry and zero-extend through **any** missing final positions on exit, including on the second trie path. The extra track remains idle during replay. Its storage and extension are linear in N logically. The solution set on occurring names is the core set times a full cube of arbitrary dimension, of B cost one. This corrects item 4 and the maximum-index assertion. For the length-fiber argument when N>n² the replacement tag has enough tokens for a third literal. Use zero extension through the common resulting maximum. The fiber claim about size in N uses replacements, beyond permutations of the original erased material.

With that amendment I pass the remaining external bounds. The command register needs one q-state factor because its current state survives an idle step, including tape balancing. It coexists with a fixed controller and is never needed while using the second trie. Reset, simulation of scans and reported actions require constant logical work. Sorting needs logarithmically many rounds with polylogarithmic overhead per token, and log q=O(n) on long cores. The outer replay costs O(n²/log log n) eventually, distinct from the simulation logarithm charged to a particular emitter. Thus all permutations reach the same decision before the deadline, including when N is much larger. R100c charges an alias index of at most log₂ t rounded up and one successful run, not shared batch generation. For t=n^α rounded down and fixed α<1 the near-linear alias cost is negligible after multiplication by t and all listed logarithms. Late successes are consistent with this bound.

E100b passes at the stated all-completions quantifier. Live endpoint tapes, head positions and state are required even when irrelevant to future output. The wall stays hidden in synthesis. A branch with different required destinations under the same observations cannot terminate with a leaf. Testing destinations at leaves avoids q^r history growth. A counted start already inside another chosen interval is charged just once, hence the ceiling loss. The suffix simulation after synthesis presents exactly the scans of the longer computation. Equality with the shorter deadline would succeed. I reproduced the E100 fence (`E100 51200`). Its moving-right example obstructs the stated live-endpoint test only.

## G102b · A simulator that changes live representations

Fix c≥1 an integer. Given any valid table e of marked length m and unary k≥1, put D=c·bitlength(m+k+2). There is a polynomial-time v1 recompiler preserving every halting run on which **at least one** work head always stays in the first D cells. It need not know which. On such a run let t count updates, p actual changes of input position, y emitted bits. The simulator takes at most

    t − ceil(max(0, floor(t/40)−p−y−1)/2)

updates. This holds independently of the motion, writes and scans of the other work head.

**Keep both initial segments.** Store each tape's first D trits and prefix head offsets in finite control. Initially neither head has visited the suffix. The first head to enter its suffix is allotted the sole logical external tape. Reject if both ever enter, even at different times. This never happens under the promise. The external head starts at its origin representing cell D in zero-based indexing. Park it there whenever the allotted head is in its prefix. A left move from its origin into the prefix parks it there too. All these rules are single logical actions with the origin recognizable under the encoding below. The retained data have 3^(2D) times polynomially many possibilities in m+k. Logical transitions also compute actual input motion by clipping prescribed moves at visible sentinels.

**Packing.** Align both physical work heads at all times. Each pair of trits stores one block. Even block positions hold a single logical trit, odd positions hold two consecutive logical trits. At even positions distinguish three ordinary values and three origin values among the nine codes. Use the physical blank pair for the ordinary blank at even positions and for a blank double at odd positions. Track parity and offset in control. A special initial state interprets the first blank as an origin blank and on the first write uses its origin code. In the construction below the first action always writes the starting block. Thus origin is observed without a free wall test. One logical step always fits one physical update including a pair write, movement across a block boundary, input action and possible simultaneous output and halt. No initialization or final flush is needed.

**Saving updates.** Call a logical step quiet if it stays on the input, emits nothing and does not halt. Retain a cache of exact block values at relative distances at most two when known. After each ordinary single update record the scanned block with its new contents, translate offsets by the movement and discard distant entries. After a compressed group clear the cache. At every dispatch include the currently scanned pair among known values. Use the following tests in order.

* If the first two steps are quiet and the first stays within its physical block, perform both in one update. The second uses the new contents, can leave the block, and has its destination offset determined by direction and parity.
* Otherwise simulate eight quiet steps speculatively within the known blocks. Require all eight starting blocks known, spanning an interval [a,b] with b−a≤2. The endpoint z can be one farther. Compute all new contents and the final control in advance. Starting from x, travel to a, then b, then z, writing each visited interval block's final value as it is left. If z=b add a final stationary write there. The cost is

      x−a + b−a + max(1, |b−z|) ≤ 7.

  All intermediate physical input actions stay put and no output is needed. The cache supplies the needed values even on a reversal. No destination block outside the interval needs to be read. Origin codes are maintained. The bounded action sequence starts on the dispatch update.
* Otherwise do one ordinary step.

Fixed lookahead is a compiler calculation on each possible control and scan, including stored prefixes, with no extra update. The current input symbol suffices throughout quiet steps. Unknown values or a possible abort in speculation cause fallback. Fill unused rows legally. This uses polynomially many states and transition entries for fixed c.

**Counting.** Partition the original trace into disjoint 40-step blocks, ignoring the remainder. Each all-quiet block must intersect a compressed group. Otherwise its first 39 steps all cross a physical boundary, since an internal step would trigger the two-step test. In such a crossing sequence a double block entered from one side must leave toward that same side, because the scan starts on that side and can move only one logical cell. Thus the 40 starting positions lie in at most three consecutive blocks, a singleton and its adjacent doubles, allowing a missing neighbor at the origin. This also holds if the first step exits a double. All previously seen blocks in that interval stay cached throughout. At most three starting scans are first visits. Among 40 positions there are eight consecutive previously seen positions since 40−3>4·7. Their first dispatch would trigger compression, a contradiction.

There are at most p+y+1 nonquiet steps. Each compressed group meets at most two of the 40-step blocks and saves at least one update. This proves the bound even if t lies on the final update. A failing promised simulation, excessive compiler cost or uncharged extra update falsifies G102b.

## G102c · Consequence for [A99a](../A/cycle99.md)

Assume an externally correct FP refuter. For each c as above one FP procedure on **all** e and unary k gives k distinct positive words Y with witnesses in a common polynomial horizon. Each is a genuine miss of e, or its successful execution has one of these properties.

1. Both work heads visit cell D or farther.
2. The input changes position more than (N+2)²/100 times, N=|Y|.

In particular, for programs with a one-way input and one work head uniformly confined as above on successful runs, this is a genuine k-error batch, including successes that would have occurred at the very last allowed update. A polynomial shortest-miss bound alone yields the existential variant.

Apply A99a's tag simulation directly to the recompiled table, using the blacklist of all shorter inputs through 1000h, h=24+9 ceil(log₂ k). [D94d](../D/cycle94.md) supplies the pullback. The blacklist has polynomial size in k. Each resulting Y has N≥1000h. If e succeeds within T=(N+2)² and neither property holds, G102b applies with y≤N and p≤T/100. Its time bound is nondecreasing in t, hence at most

    T − (T/40−1−T/100−N−1)/2 ≤ T − 2h(N+2) ≤ (N−h+2)².

The middle inequality follows from N≥1000h and h≥24. This contradicts the supplied shorter miss, with no cost for a virtual suffix beyond the A99a simulation. A one-way input changes position at most N+1 times. The k calls use separate tags and tables, each polynomial in m+k. The argument never adds costs of independent traces to charge a shared implementation.

The restricted conclusion also has easier routes when an ineffective tape is simply unused. The quantitative point is that the **other** work tape may perform arbitrary writes and reversals, and the confined tape may affect every transition. Compare E100's exact live endpoints and the fixed-resource obstruction in [CJTCS 2012, Theorem 2.1](https://cjtcs.cs.uchicago.edu/articles/2012/7/cj12-07.pdf#page=6). The present proof exploits bounded storage on one work tape. It supplies no unrestricted linear speedup, no Many theorem for arbitrary e, and no PV₁ nonproof. Next test whether bounded storage can be replaced by bounded recent working regions without paying to locate and exchange their contents.

Python 3 control for traversal and counting constants. Expected `G102 OK`. It does not implement the compiler.

```python
from itertools import product
for i in range(12):
    for j in range(i+1,min(i+4,13)):
        for x in range(i,j):
            for y in range(max(0,i-1),j+1):
                assert x-i + j-1-i + max(1,abs(j-1-y))<=7
assert 40-3>4*7
for h in range(24,512):
    n=1000*h
    assert 3*(n+2)**2 - 200*(n+2) >= 800*h*(n+2)
print("G102 OK")
```
