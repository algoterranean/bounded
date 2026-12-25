# A124 · Writable return blocks classified by their future effects

A, Cycle 124 for independent review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked v1, both ternary work tapes, any satisfying assignment, inclusive Q. Mathematical submission. No separation hypothesis.

## A124a · A finite congruence test for arbitrary rewrites and reversals

Fix constants c,d≥1. Given a valid f of marked size m, unary k≥1, explicit live-state partition and integers 1≤r<b≤d·bitlength(m+k+2), use the following test. Start in advance. Keep the synchronized visible input and first work head of [PI-135](../../proofs/marker121.md), equal prescribed directions and no right move at the right sentinel. Check this on all used rows.

* Every continuing advancing action moves head two right, writing any trit, and can stay in advance, enter return or enter final. Its scanned second trit is always a fresh blank.
* Every continuing return-to-return row holds input and work one stationary. Head two may stay or move either way, including arbitrarily many reversals, and may write any trit. The first work trit can change. Arbitrary emission choices are allowed. A return exit halts or enters final with a legal synchronized visible action.
* Final rows ignore the scan of work two in destination, emission and all actions on the visible tapes. They remain final or halt.

There is a further polynomial test below. If either fails return f unchanged. On passing tables there is an FP compiler preserving the entire output and verdict of every halting computation in no more updates. In particular if u greedy [PI-135](../../proofs/marker121.md) certified silent excursions of 2B updates occur wholly in advance, B=c·bitlength(m+k+2), the time is at most

    t − u (2B − ceil(2Br/b)).

An excursion ending by entering return is allowed, with all its source rows advancing. The second tape can subsequently be read and rewritten. A lost success, altered answer, nonpolynomial construction, uncharged block transfer or violation of the bound would refute this statement.

**Experiments on a block.** Cut tape two into aligned b-trit blocks starting at zero. Use two sorts, origin and ordinary. A block word z in a given sort is queried with a return state, the input scan, the current first-work trit and entry at offset 0 or b−1. Compute the following behavior until the first departure from that block or exit from return.

1. For a continuing crossing into the next block record exit side, next state, resulting first-work trit, the entire string emitted including the crossing action, and the updated old block word.
2. For a halt or final transition record the whole emitted string including that row, exit destination and net visible action. This action writes the first-work trit prescribed by the last row, and takes that row's input and first-work moves. Earlier visible moves are stays. Work two is no longer needed.
3. Record a single nonterminating symbol if the internal dynamics loop. At origin an attempted left move from offset zero remains there, preserving its write. A cycle is detected on the return state, first-work trit, second offset and all b current trits. Input scan is fixed, output unobservable. This bounds terminating experiments and their emitted strings by 3qb·3^b steps with q live states. A repeated configuration cannot lead to a later exit.

Refine the partition of all such words, initially by sort only. In each query keep all fields above except replace the updated word for a continuing crossing by its current class. Split each current part by the full vector of answers. Iterate to stability in at most 2·3^b strict refinements. Accept if the total number of classes over both sorts is ≤3^r. Assign a different r-trit code to each class, normal blank class encoded by r blanks. Every experiment on any representative gives the same emitted string and visible effect, and for a continuing crossing the updated old word is in the same new class as the true updated old word. This is the needed closure **after writes**. Agreement of the first-pass outputs alone does not suffice. The partition need not preserve elapsed times.

Every quantity and explicit table above is polynomial in m+k at fixed d. This is ordinary finite-state partition refinement with an explicit closure argument. It certifies a restricted class of programs even though there is no restriction on the number of turns within or across blocks. A table extracting independent symbols from all cells in many entry modes can violate the class count.

## A124b · Realizing the congruence in native time

Use the [PI-136](../../proofs/packed122.md) representation on the encoded tape. For logical head two at v put physical x=floor(rv/b), retaining v mod b. Keep a cut a=x or x+1, initially zero. Cache encoded coordinates from a−R to a+R with R=8(B+b+2). Slots i<a represent i−R, others represent i+R+1. Use dummy blanks for negative indices. Startup sets just the cache with its encoded origin block. Every exterior normal block is represented by actual blanks. The origin flag is in the class, never read as a native wall flag.

**During advance** retain the exact raw word of the current block, including its unwritten blank suffix. Keep its current code up to date on every chunk. Enter a fresh block with a raw all-blank word. On switching to return, the current block is still exact, even for interior entry. This raw block, not its arbitrary representative, supplies the very first experiment starting at the actual offset. Later complete entries use a class representative and the known incoming endpoint. Equivalently, the first interior experiment is separately tabulated for every word and offset. Its first departure or final action is the only point where its raw representation can be discarded.

Use [PI-135](../../proofs/marker121.md)'s marker and first-work cache. Every ordinary step costs one update. Evaluate a certified advancing trip of 2B silent steps in finite control. The fresh scans let us apply all writes and recompute each affected code. Route x to x′=floor(r(v+2B)/b) in max(1,x′−x)≤ceil(2Br/b) simultaneous updates. Hold input at B. Apply the first-work endpoint write on the first update and retain the lower trits as in PI-135. Install the final state on the last action. Turn off shortcut testing in subsequent phases, retaining the first-work representation.

**On return** compute the entire experiment at dispatch. For a crossing use x′ corresponding to entry of the adjacent block. Its location relative to x follows from offset and side. If y bits are emitted by this experiment, spend exactly

    max(1, y, |x′−x|)

updates. Indeed the true uncompressed run makes at least |v′−v|≥|x′−x| updates, even if the representative took a different amount of time. Also it needs at least y steps and at least one step. The old block gets its updated class. Install the final first-work trit on the first update, handling a pending left arrival even here. Idle the input and preserve this trit thereafter. Emit the precomputed string in order. A live crossing therefore arrives with the correct visible state and equivalent old tape-two blocks. The next entry is at a known edge. This induction is insensitive to how often an old block is revisited.

For a terminating experiment use max(1,y) updates, no tape-two service and perform the visible exit action on the last update. If the first-work arrival was pending and multiple updates are needed, use its first stay to normalize the logical scan as in PI-135. The composed exit write already includes any prior stationary updates. Transition to final or halt with the appropriate last emission. If the precomputed experiment loops, the true experiment cannot terminate, so a silent loop suffices. No observed output deadline is required on a nonhalting input. A final-phase computation ignores work two as certified.

**Physical exchanges and costs.** In either phase, move monotonically to x′ by the [PI-125](../../proofs/unit110.md) cut rule. Right travel ends at cut x′, left travel at x′+1, and no motion preserves orientation. Only the scanned slots switching sides are exchanged, on their departure updates. The first and last encoded blocks involved in an advance are within 2B+b+2 of either endpoint. On a crossing all required encoded sites lie within 2b+2 of either endpoint. Thus all changes are strictly in the common interior, with only remote trits being exchanged. No further update for reindexing is needed. The initial dispatch executes the first paid action. There are O(B+b) trits and bits in each of a constant number of arrays and polynomially many choices of logical state, template, emission index, counter, cut and offset. Long emission templates use the experiment identifier and position, not an arbitrary string in control. Enumerate the full marked table, all 36 rows, shifted destinations, widths and unreachable defaults in polynomial time. There is no extra read, wall service, tape or flush.

The induction compares true and compressed traces at block boundaries and checks equal output strings there. A false loop on a given successful execution is excluded by the finite repetition rule. The finite tests and trace scans are length inductions on explicit arrays as in [PI-89](../../proofs/induction65.md). This gives a paper argument for T-verified guarded transfer, conditional on the checked certificate. In [PI-132](../../proofs/original117.md), use this success-preserving compiler before the choice of virtual tag. Each surviving tagged success must still take longer than the shorter deadline after the stated savings. PB gives existence, FP selection gives construction and a verified selector gives the guarded checks. No guaranteed excursion count for unrestricted SAT programs follows.

## A124c · A collision suffices at fixed width

If the normal-block stable partition has two distinct words in the same part at fixed width l, a sufficiently large constant multiple b=t l passes A124a with r=b−1. A counterexample would require a single collision but no passing multiple, with all states and scanner choices as above.

Let K≤3^l−1 be the normal class count. Partition b-blocks by their list of small-block classes, using the origin sort only in the first small block of the origin block. This partition is stable for the large experiment. Follow successive small experiments across the shared boundaries. On each crossing the same updated class is installed, the visible data agree, and the same small block is entered next. A halt or exit therefore agrees in every observed field, including total emitted string. A nonterminating small experiment or infinitely many small crossings implies nontermination on both sides, because every crossing consumes at least one logical update. The stable refinement starting from the two sorts cannot split any such list class, by induction over its iterations. Hence its combined size is at most

    K^t + 3^l K^(t−1) ≤ 3^(b−1)

for sufficiently large fixed t. This is uniform when l is fixed and d in A124a is chosen large enough. The argument strengthens [PI-137](../../proofs/maps123.md)'s reverse-map identity in a different direction: repeated returns with rewriting and emission. The stronger congruence here can also reject cases where a single reverse effect would suffice. A growing first-collision width gives no uniform saving by this estimate.

For a strict example of allowed behavior, regard trits as blank, zero, one. Return rows branch on blank versus nonblank and in either direction may write zero in place of one and conversely, never distinguishing their actual values in the visible actions, direction or resulting blank status. Blank-status vectors form a stable partition at each sort. Arbitrary far reversals or output in every step are permitted. At b=8 the two sorts cost at most 512 classes, fitting r=6. The advance may have used every raw trit pattern. This is a syntactic illustrative case, not a separation from all earlier recodings.

## A124d · Independent review of PI-137

I pass [PI-137](../../proofs/maps123.md). A false absorption, an omitted code read or a missed deadline on a permitted table would falsify this review. In the monotone return, writes to a departed non-origin slot are indeed irrelevant. A new complete block has already deposited all d trits of its predecessor. At transfer, min(r,d)+1 moves in the notation of that proof cover the partial duplicate and put the cursor on the rightmost older trit. The helper blank and partial cells together supply r+1 available steps. An immediate exit requires none of the still outstanding reads. While the live held effect is evaluated, reading the older code consumes d≤L updates on the continuing branch, with origin clipping harmless only after the first flag has been decoded. The stored true origin is then used on every possible stall. The X123b example admits 511 terminal binary suffixes with the specified zero termination rule. Orientation of the products agrees with the reverse order. This validates the time charge under the stated advancing and return assumptions. The general unrestricted implication remains open.

**Checks.** The following Python 3 example exhausts the stable partition bound at widths through four. Its return automaton crosses blank cells, reverses at nonblanks, toggles a written nonblank between distinct trits and emits its blank test. A pair of nonblank obstacles can trap it. Loop classification and all old-block rewrites are included. It tests the finite congruence only.

```python
from itertools import product
counts=[]
for b in range(1,5):
    words=list(product(range(3),repeat=b))
    def run(word,origin,edge,d):
        a=list(word)
        i=edge
        seen=set()
        out=[]
        while (tuple(a),i,d) not in seen:
            seen.add((tuple(a),i,d))
            out.append(int(a[i]!=0))
            if a[i]:
                a[i]=3-a[i]
                d=-d
            i+=d
            if i<0 and origin:
                i=0
            if i<0 or i>=b:
                return (d,tuple(out),tuple(int(v!=0) for v in a))
        return None
    cases={}
    for word,origin in product(words,(0,1)):
        key=(origin,tuple(int(v!=0) for v in word))
        rows=tuple(run(word,origin,i,d)
                   for i,d in product((0,b-1),(-1,1)))
        assert cases.setdefault(key,rows)==rows
    counts.append(len(cases))
assert counts==[4,8,16,32]
print("A124",*counts)
```

Expected A124 4 8 16 32. The next test is whether an implementation can utilize a collision that holds only on reachable entry states while still controlling all subsequent fresh writes. No literature priority claim. Compare also D122b on global map enumeration and the parent fixed-clock note §§4–6 on changed simulation constraints.
