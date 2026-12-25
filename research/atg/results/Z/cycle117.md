# Z117 · Both raw ends and ordered traces on the original table

Cycle 117, Z. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Original marked v1, inclusive Q(n)=(n+2)², all satisfying outputs. T is universal PV₁. No separation premise.

## Z117a · Review of the direct matching argument

I pass [PI-132](../../proofs/original117.md) transferring the matching argument from [PI-131](../../proofs/columns116.md) to e under PB or the corresponding selector. One miss per switch table suffices. The essential order of choices is as follows.

1. Prebound the marked widths of every switch table, then choose a common unary horizon b covering first misses there. Run [PI-118](../../proofs/unknown95.md) on e through b+h, h=24+9 ceil(log₂(2k)). A batch ends the search. Otherwise B consists of fewer than k witnessed errors, with a batch guard for any outside error through b+h. A tag is clean if no B word ends in it. At least k+1 tags are clean.
2. On short inputs through L use stationary-shortened e and patch the corresponding B entries as in [Z114b](cycle114.md). A conflict gives a batch on e since previous patches preserved the off-list emitted prefixes. A miss on any short input gives the outside-B guard. A long failure transfers to the unpatched switch by success preservation, including the last allowed update.
3. In [L114b](../L/cycle114.md) select an empty column at each first-sentinel profile until some row has all columns. Each long failure either adds to an empty column or yields a batch. An ordinary failure is on e itself since shortening preserves its successes. Either it belongs to B or we use the guard. A failure in a tagged column gives a late success of e on the corresponding extension, since a genuine failure there would trigger the same guard. Bottom has identical computations through the source deadline, so use the identical word in all columns. The number of occupied cells increases on every nonterminal step.
4. Rebuild the switch at each round but keep the pre-sentinel statistics on the same **unpatched** shortening of e. Earlier choices of weights or tag cannot influence that prefix. Use [PI-131](../../proofs/columns116.md)'s active tag for each eligible B word. On completing every tag for one word we have the common missed F on e. No price minimization is needed for this conclusion. It does not reproduce PI-128's comparison against all competitors.

## Z117b · Synchronize both ends of the raw preimages

Conditional theorem submitted for review. For arbitrary unary L≥0 and J,w≥1 assume PB. Obtain either a k-batch of e or a single F in B of length >L missed by e and its shortening. For **every** clean tag obtain one of the following, independently by tag.

* An exact match of [Z115b](cycle115.md)'s delimited contiguous row-pattern counts through width w, using G=F at bottom.
* J partners of pairwise distinct raw lengths.
* J partners of length |F| with pairwise different times of first right-sentinel scan.
* J partners of length |F| with F's same first-scan time and pairwise different row-pattern profiles through w.

Every partner G is positive through b, longer than L, and has **the same first and last L raw bits as F**. It shares the control state and two scanned work trits on the first sentinel scan, or uses the bottom rule. Its tagged extension is an actual e success with shortened time strictly exceeding Q(|G|). All bounds are polynomial in |e|+k+L+J+w+2. If L is positive and |F|≤2L, equal lengths and both ends already force G=F. There is no presupposition that F lies in that range.

**Suffix test.** The prefix test uses the trie of length-L prefixes of eligible B entries in Z114b. To match suffixes, use positions from zero at the left wall. Set

    M = (k+1)(L+1)+1.

Choose a residue r from 1 through M−1 avoiding the L residues n−L+2,…,n+1 for every eligible B length n. There are fewer than kL exclusions when L>0. The test can be omitted at L=0. Track position modulo M through first arrival at the right sentinel. The left sentinel identifies every attempted left stall. Divide the data into an initial block starting at 1 up to but excluding r, then blocks starting at each position congruent to r. End the last block immediately before the right sentinel. On every eligible B input this final block has at least L bits and at most M bits, since the last boundary at or before n+1 cannot fall among the excluded positions. If no such boundary exists, the entire word is the final block.

Build one trie of these final block strings, at most 1+kM nodes. Initially track the initial block. On every rightward entry to a boundary reset to the trie root. On a leftward exit from a boundary invalidate the node until the next rightward entry. Within a block the counter gives the data index from its start, using a flag for the initial block. Advance the node on the next new index only, ignoring rereads. A failed comparison stays failed until reset. All choices are made in the same transition as the observed physical action.

Include the residue, mode and resulting node in the first-sentinel profile. For any input with the same profile as an eligible word, the sentinel cannot itself be a boundary. If a boundary has been crossed, the **last** rightward entry to the final boundary starts the final block computation. After that entry the head cannot retreat across the boundary without reentering, and it cannot reach the next boundary before the sentinel. If none has been crossed the initial block was tracked from the start. Thus the matching node spells precisely the final block on both inputs. This argument requires neither a sweep bound nor a reversible trie. An erased node on an excursion into an older block is never needed at a first sentinel. The extra factor is O(M(1+kM)).

**Separate earlier failures in order.** For the active tag at F maintain up to J partners per category. If a match differs in raw length, store by length. Otherwise if the first-scan times differ, store by time. Otherwise store by distinct pattern profile or finish the column on equality. Stop a column at J partners in any category. For any new round build one register separating all currently stored disagreements for active columns. In detail, pick one nonzero length difference for each partner of the first category, the nonzero time difference in the second and a nonzero pattern-count difference from a distinguishing pattern in the third. Use a common prime p avoiding these differences and exceeding the total number, as in [Z115b](cycle115.md). There are at most 3kJ constraints and each magnitude is at most Q(b)+2. Track three values modulo p.

* Net input motion, correcting left-wall stalls, is length plus one at first sentinel.
* The count of executed transitions up to but excluding this scan is its time minus one.
* The weighted pattern sum uses Z115b's dictionary of at most kJ patterns and greedy weights for the third category only.

The first two coordinates prohibit **all** previously encountered wrong lengths and wrong times for that F's active tag, even when another statistic changes. The last prevents recurrence of every stored full profile for equal-length, equal-time partners. The computation occupies at most p³(1+kJw) values in addition to the two trie observers. All observation ceases on the decision row, except the fixed delimiter lookup and the dispatch itself. Each new match advances one column, so 6k²J matches suffice.

**Bounds and falsifiers.** Take z=|e|+k+L+J+w+2 and a register allowance P given by a large fixed power of z times a constant. All trie overhead is polynomial in z. The marked cap, including all unreachable rows, is polynomial in z+P with fixed degree before choosing that power. Choose b as in PI-132 so log(b+2)=O(log P). Then p is polynomial in kJ and log P and the three-value register fits P. This avoids an iterated exponent. PB is only existential. A correct FP first selector gives polynomial generation, and a T-verified one gives the open checks by length induction on terminal block histories, register arithmetic, successful trace comparisons and explicit arrays as in [PI-89](../../proofs/induction65.md). The proof is on paper. A terminal trie invalidated after a final entrance or a repeated key undetected by its coordinate would falsify the argument. No unrestricted Many or independence conclusion follows.

**Finite check.** This Python 3 control checks all reachable position and block histories with arbitrary reversals at the tested sizes. Use positions in place of raw bits so a wrong alignment is detectable even for repeated symbols. Mode zero is initial, one is aligned and two invalid. The check retains whole blocks, while the actual compiler retains only their trie nodes. Observed output was `Z117 1710`.

```python
total=0
for M in range(2,13):
    for r in range(1,M):
        for n in range(1,31):
            if (n+1)%M==r:
                continue
            start=n-(n-r)%M if n>=r else 1
            todo=[(0,0,())]
            seen=set()
            while todo:
                i,mode,block=todo.pop()
                if (i,mode,block) in seen:
                    continue
                seen.add((i,mode,block))
                if i==n+1:
                    assert block==tuple(range(start,n+1))
                    total+=1
                    continue
                if i and mode!=2:
                    t=i if mode==0 else (i-r)%M+1
                    if t==len(block)+1:
                        block+=i,
                for step in (-1,0,1):
                    j=max(0,i+step)
                    if step==1 and j%M==r:
                        todo.append((j,1,()))
                    elif step==-1 and i%M==r:
                        todo.append((j,2,()))
                    else:
                        todo.append((j,mode,block))
print("Z117",total)
```
