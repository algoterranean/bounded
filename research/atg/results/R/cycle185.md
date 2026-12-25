# R185 · Solve Horn clauses in order of index size

Cycle 185, R for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md), inclusive Q, arbitrary satisfying output. External paper proof submitted for review.

## R185a · A two-tape implementation without any dependency order

For every horizon b, every n≤b and every ordinary Horn instance in the native unary syntax, from the pending right-wall action with both work tapes expendable and arbitrary, solve the instance in O((n+1)w⁵) updates with poly(w) states, w=bitlength(b+2). This includes generating a model through the exact maximum when satisfiable. One can instead use supplied sign conventions computed by a unary finite automaton, simplify a prescribed assignment to X⊆[p] and skip a given ℓ≤p initial output bits if already agreed. The state cost then also pays polynomially for p, the automaton and the trial menu. A bad least model, excess traversal cost, unbounded register in control or extra work tape refutes the assertion.

This strengthens the proposed layered version of [D180a](../D/cycle180.md). In that version an array initially false on the next n cells can be addressed at cost O(i+1) per unary name i including return to its separate base trit. Hold the input on returns. At each layer check all premises first and rescan an enabled clause to write the head, charging a constant number of crossings even with the head first. Strictly lower premises outside X suffice by induction. The new argument permits cycles and arbitrarily deep chains. [E104b](../E/cycle104.md) used synchronous closure with a full pass per round. [Dowling and Gallier §5.2](https://www.sciencedirect.com/science/article/pii/0743106684900141) use indexed graph arrays. No indexed read bound is imported here. Compare the parent fixed-clock speedup note §6 on padding, absent here.

### Partition the data, not the dependencies

After simplifying X and applying the conventions, a definite rule has a positive head and a conjunction of premises. Keep headless constraints for final verification. Discard satisfied clauses. Repeated copies of an identical head in a promised Horn word can be treated as one. The separate issue of testing that promise before releasing the tapes is addressed below.

Use levels j=0,…,L where L=floor(log₂ v) and v is the maximum original name. Handle v=0 directly. Level j stores one incidence record for each surviving occurrence with name i in [2^j,2^(j+1)). Each carries a copy of its variable truth, initially false. For each surviving nonempty clause C put one summary record at every level from zero to floor(log₂ max(C)), **including the gaps**. An empty simplified clause fails the trial immediately. Every record has a clause identifier. At a level the summary stores three Boolean values.

* Local is the conjunction of premises in that level, with empty conjunction true.
* Lower and upper are conjunctions of premises in all strictly lower and strictly higher levels of this clause respectively.

Within one level a sort by clause lets us recompute local and mark enabled heads from the three bits. A sort by variable broadcasts the OR of old truth and all such proposals to all copies, recording whether any false variable turned true. Unchanged names keep their truth. All proposals for this level use old values. These are forced derivations in every model.

### Direction of travel

Initially ascend from zero to L computing local and sending lower AND local to the next summary of the same clause. A missing neighbor needs no transmission. Begin descending at L, using upper=true at each clause's top. At level j test heads as above, with upper supplied by the descending sweep and lower retained.

* With no change, send upper AND local down one level. End on a no-change step at zero.
* With a change, recompute local at j and **ascend from j** just as at initialization. Resume descent from L, without visiting any level below j during this ascent.

At every descending test the lower information is exact. Its last upward computation included every change strictly below the current test, since each such change starts a new ascent. Upper information is exact by the uninterrupted no-change descent so far. Stale upper bits encountered while ascending are ignored. Thus every update is justified. Monotonicity guarantees termination. After the last change it is possible that some lower levels have not yet been tested with that change, but the final uninterrupted descent tests all levels. This proves closure. The resulting least model passes the headless constraints iff any model does, since these constraints can only be violated by adding more true variables. A final global check is also possible.

### Why this fits

Write a_j for the number of incidence and summary records at level j, plus one delimiter allowance. Then

    Σ_j 2^j a_j ≤ 2v + Σ_occurrences i + 2 Σ_C max(C) ≤ 2v + 3 Σ_occurrences i.

Here the first sum on the right after 2v ranges over surviving occurrences. The whole bound is O(n) by unary syntax. Between consecutive descending tests at j, a change took place at some level ≤j. Each such change makes a fresh name below 2^(j+1) true. Therefore there are at most 2^(j+1) tests at j. The same bound applies to upward visits including initialization. Each transmission touches only adjacent levels, with weights differing by two. The entire schedule costs O(n) record visits before the logarithmic factors. It would be invalid to charge a rescan of a whole wide clause at the top weight. Only the summary and actual local incidences are visited there.

### Physical realization

* Use trits 0 and 1 for fixed-width records of O(w) bits and the third trit for delimiters. Anchor each tape by overwriting its starting cell and use only space to its right. Treat a run of consecutive empty levels by counting delimiters, with level number in finite control. Newly allocated data and delimiter cells are overwritten before use. No hidden boundary is sensed.
* A preliminary reverse or forward sweep computes v by binary counters on the second tape. For each level in order make a fresh forward input sweep with return. Use the second tape for a fixed number of w-bit registers, including a clause serial, current index and maximum. Count a clause once to determine simplification, maximum remaining name and whether to write its summary. Back up to its own opening, then emit its level incidences by a second traversal, appending on tape one. Clause openings and closes are separate three-bit tokens. Only constantly many traversals per clause per level are required. Incrementing, comparing and copying fixed-register fields by shuttling within O(w) cells costs O(w²) per token or field. The number of levels is ≤w. Any name automaton is updated in finite control. At completion bring both heads back to their bases by the known short scratch length or the known number of record delimiters.
* Keep the second head aligned with the first at the start of every local operation. It supplies disposable workspace. A stable binary radix sort of one level, or a pair of adjacent levels, costs O((a+1)w³) steps for a records. For a pair, compact the internal delimiter out by a one-cell shift, preserving the exterior delimiters. For each successive low-to-high key bit sweep tape one twice, copying zero-key-bit records in order to tape two on the first sweep and appending the others on the second. Inspect that bit by a local excursion before copying. Rewind tape one between sweeps. Delimit the copy and return both heads, then copy back. Process only the indicated segment. On tape two write the starting delimiter before any copy even if prior scratch displaced it. While compacting a pair use a temporary end delimiter one cell to the left of the old end. Before leaving a pair restore order by level, reinserting the internal delimiter by a local shift using the level fields (also for an empty bin), then align the two heads by equal displacement. Reposition within the segment as needed. Every rewind uses a written delimiter. No record, address or counter of w arbitrary bits is held in control.
* For transmission sort the pair by clause identifier and level. The two summaries when present are grouped next to one another by putting summaries first within a clause. Compare adjacent identifier fields by O(w²) shuttling. A single remembered bit suffices to pass the conjunction in either direction. Other group reductions within a level use the same comparisons, one sweep to reduce and a reverse sweep to broadcast, with constant flags. Movement between consecutive operations can follow the current level boundaries on both tapes, at most the traversals already charged. Distinct groups do not require a return to the global base.
* After closure first copy the full file across, dropping internal delimiters by counting the ≤w levels, and copy it back as one delimited segment. On both tapes this final stage needs only the two exterior delimiters. Sort all incidences by clause for verification. Sort them by name for output. Iterate the positions 1 to v using a binary counter on tape two and the sorted truth records on tape one, taking one representative per name and the default false in the chosen convention on absent names, except for prescribed X. Recover the original convention by advancing the unary automaton once per position. The preliminary maximum can be recomputed from the input after sorting. Skip the agreed prefix. Emit at most one bit per action and accept, charging also a silent final action. Rejected trials need no output and can return to the marked bases before rebuilding. During construction the second head stays in fixed scratch at base, during local sorts it returns in alignment with the first and after final compaction each tape has one segment. A failed trial resets before reusing that scratch. All input sweeps, resets, local sorts, extra passes and output fit the displayed bound. Loop indices for bits and levels are O(w) in fixed arity. Complete all 36 rows, shifted halts, exact widths and marker. No dependence polynomial in b itself enters the table.

## R185b · Safe service after a passive test

Assume PB and the protected [R178a](cycle178.md) outcome. Fix p, a sign convention with polynomial unary state budget and X⊆[p] of size g at most a fixed multiple of the bitlength of the initial parameter sum. Suppose each long listed word has preprinted length ℓ≤p and every clause outside X in that convention has either only small positive names ≤p all equal, no positive names, or exactly one positive occurrence with name >p and no other positive. Then obtain k genuine e misses through one polynomial enlargement. A word with arbitrary many copies of one **large** positive name need not pass this sufficient test. A lost old success on a passing positive or a listed loss under these assumptions refutes the claim.

During the physical scout walk use [R120a](cycle120.md) complete clause and literal crossings. Keep the first small positive name and any conflict by idempotent forward observations within a clause. Count **large positive occurrences** by adding on complete forward literal traversals and subtracting on complete backward literal traversals. A forward clause opening initializes the count. A backward exit at that opening discards it. Backward entry through a close leaves the clause inactive until its next forward opening. A complete literal traversal in either direction discloses sign, threshold and unary automaton value. On a unary run count distance from entry by signed stroke crossings until reaching the automaton preperiod and p, with a sticky flag on crossing that threshold. Keep the signed residue modulo the eventual period throughout. On a complete traversal even after backtracking the maximum distance reached is the true length. On exiting the entry side discard the partial computation. A backward traversal sees the sign last. The signed count is the number of large positives to the left within the current clause at complete literal boundaries. Exceeding one therefore permanently bars service. At a completed forward clause crossing also reject any conflict among small names or a mixture. At the first physical wall all clauses have been checked. Count preprinted length with saturation. This gate uses no tape and adds no action.

Release only on both this gate and R178a. Try the 2^g assignments to X using R185a. On a positive at least one trial gives a model. Under no batch every prior emitted position agrees with every model and is within v by [A167b](../A/cycle167.md), so the original prefix is safe even without keeping its bits. Choose r a sufficiently large fixed constant times 2^g(w+1)^5 before B, with the associated D,H and short cutoff. R178a covers the complete service. PB absorbs fixed powers of w as in D180a. All other inputs continue the protected simulation. The outside [D94a](../D/cycle94.md) short patch and [PI-118](../../proofs/unknown95.md) finish the contradiction under no batch. The compiled choices need only exist. An FP selector gives the guarded version with choices supplied. No verified selector or independence conclusion follows.

The finite test cannot silently identify two large heads by residue. For instance (x_i or x_j) with distinct aliased names and a negative unit on one may require exactly the other. The schedule solves promised Horn words even with repeated identical heads after release, but a passive proof of that promise must cover off-list inputs. Likewise a preprinted length known only modulo a prime is insufficient to skip the correct number of output bits. These remain separate conditions. Compare [D180a](../D/cycle180.md) on providing a free position.

**Control.** Python 3 checks the descending schedule and visit bound against direct closure on three-rule families. It evaluates full premises directly and does not test tape movement. Expected R185 262144.

```python
from itertools import product
names=(1,2,3,4)
rules=[(h,tuple(x for x in names if mask>>(x-1)&1))
       for h in names for mask in range(16)]
def level(x): return x.bit_length()-1
count=0
for rows in product(rules,repeat=3):
    f=set()
    for _ in names:
        f.update(h for h,b in rows if set(b)<=f)
    model=set()
    visits=[0]*3
    i=2
    while i>=0:
        visits[i]+=1
        heads={h for h,b in rows if level(h)==i and set(b)<=model}
        if heads-model:
            model|=heads
            i=2
        else:
            i-=1
    assert model==f
    assert all(t<=2**(j+1) for j,t in enumerate(visits))
    count+=1
print("R185",count)
```
