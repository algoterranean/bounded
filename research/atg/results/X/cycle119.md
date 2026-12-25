# X119 · A late first sentinel and a single missed word

Cycle 119, X for PI review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md), unrestricted native SAT verifier, any satisfying answer, inclusive Q(n)=(n+2)². No separation premise. A restricted family of inputs in the counterexample below is an explicit limitation.

## X119a · Audit of the original-program transfer

I pass [PI-132](../../proofs/original117.md), [PI-133](../../proofs/edges118.md) and [X118d](cycle118.md) with their stated existential, FP and guarded verification distinctions. A key repeated after separation, a hidden b-sized state factor or a loss of a successful last-bit action would refute this review.

* At any fixed polynomial observation allowance P, the state cap includes the prefix and terminal tries, the length counter, all suffix and continuation copies, and all ≤k short repairs. When the eligible B words are long, the observed trie strings still have lengths bounded by L or by (k+1)(L+1)+1 for terminal blocks. The final-block argument survives any leftward excursion since either no boundary was entered or the latest rightward entry to that final block necessarily observes it through the sentinel. The unpatched observation uses the original shortening and the repaired switch supplies a missed input only. It is essential to replay the former on the returned input. Simulated early output and actual success at equality both transfer.
* The cap chosen before b bounds entire marked widths. A polynomial b in P and the external inputs then suffices by PB or the first selector's output bound. The [PI-118](../../proofs/unknown95.md) query lifts may reach beyond b+h, but still only polynomially far. Their sizes never enter the switch cap. With unary D, even a moment discrepancy costs only O((D+1) log(b+2)) bits. One avoided prime divisor list per active key and a prime larger than the number of active constraints suffice. At its last nonzero coordinate each discrepant vector forbids only one coefficient. Modular position and the single combined sum of the raw and derivative weighted polynomials require p² possibilities plus constant scan memory, independent of the number of powers. Separate count registers for every moment would break this bound. The full observer is polynomial in the supplied parameters and log(b+2) at **fixed** raw scattered-subsequence depth. Increasing P by a fixed power and constant covers it. A prime search, full table construction and validation of the earlier traces may use polynomial time in b.
* For a leftward arrival, subtract at the residue of the new location plus one, using the retained right bit and the XOR of that bit with the destination bit. Use the artificial zero at the left sentinel. No crossing is lost at a stay, and no data contribution remains pending on first entry to the right sentinel. On exact equality of moments through D, deleting common one positions from either comparison leaves two disjoint sets of equal size t. For 1≤t≤D the power sums determine all coefficients of the monic polynomial with those roots by the elementary symmetric recursion, contradicting disjointness. A nonidentical equal-profile pair therefore has ≥2D+2 disagreements in each binary representation and ≥D+1 runs in the raw XOR.
* Select empty bins before each comparison. Every new returned unpatched miss either gives a batch, fills the current bin, or settles all bottom modes. The ordinary completion is in B. An earlier wrong length for that active word and tag cannot recur since the length residue is different irrespective of history. Wrong times and augmented profiles at matched earlier levels obey the same exclusion, each with its corresponding observer. The changing weight choices have no effect on any underlying pre-sentinel path. All loops and integer products above admit polynomial arrays and scans with the length induction of [PI-89](../../proofs/induction65.md), assuming verified selection for that internal version. I have not mechanized the proof.

## X119b · Exactly one failure on the name-one fragment

For each integer s≥0 let F be 2^s repetitions of the clause (x₁ or ¬x₁), of length N=24·2^s. There is a valid native table with O(s+1) live states for which **all** of the following hold.

1. Among all positive formulas with largest name at most one, at all lengths, the only missed word is F.
2. Through Q(N) the input head on F has never scanned position N+1. On every nonempty positive of that fragment different from F, the only answer bit is emitted on acceptance exactly at Q(n), in the first right-sentinel scan. This includes every nonempty well-formed clause extension of F still positive on that fragment.
3. On the nonempty tests every nonterminal transition changes input position. Thus [A99a](../A/cycle99.md) deletes nothing, and the regular dispatches of [PI-126](../../proofs/path111.md) save no updates even if every probe were free. Any policy simulating the shortening until its first right sentinel and only then choosing a virtual suffix, no matter how powerful its observation, still misses F. Off-target PI-127 insertions follow the simulated actions on F until a held halt and cannot change this omission.

An earlier first arrival, an unaccounted step, an unbounded control counter or any further missed word in the stated fragment would falsify this construction.

**Input clock.** The physical input and tape one move together. Start right, left, right from the origin, accepting the empty word silently on its earlier first sentinel if present. On nonempty words the standard data phase now begins at position one after three updates. On the first data phase for position i, process that bit once by finite control, marking position i on tape one and moving both heads left. Go all the way to the input left sentinel then right to this mark, a total of 2i moves. Erase the mark on departure. Normally make one extra left-right pair, then advance one place right. No data is processed during the sweeps except on entry to a new phase. All intermediate positions through this phase lie at or below i.

If the prefix just processed is exactly F, add an extra left-right pair, setting a flag. At the next data phase if any, omit the normal pair and clear the flag. These cases cannot coincide. Thus on a nonempty word of length n, position n+1 is first reached after

    3 + Σ_{i=1}^n (2i+3) + 2[the word is F] = Q(n)−1 + 2[the word is F]

completed updates. The initial three steps respect this assertion even for n=1. The next update at the sentinel accepts and emits the selected bit. On F this is two updates late. Every proper extension repays the extra pair at its next bit.

**Second work tape.** Count processed positions in ordinary binary until reaching N. At the beginning of phase i≤N, store i−1 little-endian starting at cell one, binary trits only, with the head on blank cell zero. Use no digits for zero. At the first step move right. Add one propagating carry and comparing the resulting digits against the fixed target N. At the first blank write a high one exactly when carry remains and turn around. Return over the binary digits to the blank origin and idle there. If the old count has b bits this takes 2(b+1)≤2i moves, so comparison is complete at the frontier mark. The first blank is handled by the forward mode and cell zero by the returning mode. The target comparison checks both bits and length using O(s+1) control states and a mismatch bit. Freeze the count upon this unique hit, which triggers delay only if the separate constant-size periodic test also matches F.

**SAT and cost.** A finite parser accumulates on each clause the mask of truth values for x₁ that satisfy it, intersecting at each close. Every nonempty positive word in the fragment has a remaining value. Its chosen bit can be emitted directly on halt. The periodic F test reads the same bits. None of the other controller components multiplies the comparison by more than a constant. Fill all 36 scan rows, including legal defaults and both halt values at the actual destination width. The full marked length is O((s+1)log(s+2)) and the table is polynomial-time constructible in s+1. There is no advice per run. Unreachable states can be added to put N inside a polynomial horizon, for example padding to Θ(2^⌈s/2⌉) states for large s, with cost polynomial in that padded size.

Compare [E112c](../E/cycle112.md) and [X116d](cycle116.md). Their pass counters first scan the sentinel early. This construction withholds that scan at a single designated word among all positives of the stated fragment. It also admits a direct linear-time parser on that fragment by deleting the timing mechanism. It neither supplies a sparse full-domain solver nor rules out other accelerations. In particular a short formula on name two can already give a miss outside the fragment.

## X119c · Necessary change of the input frontier

Any native program that solves the preceding F while never scanning position N+1 through Q(N), freezing on halt, fails on k distinct positive name-one extensions for every unary k≥1, of length N+39+9 ceil(log₂ k). Indeed its one output bit is fixed on every extension up to and including acceptance. Append the name-one unit requiring its opposite and one of k distinct [A99a](../A/cycle99.md) tags. Every resulting word has the opposite unique satisfying bit. Thus a repair retaining all the successes of X119b must advance the input frontier. This restriction applies to the new program's **physical** motion even if it may change all work actions. A successful frontier-preserving repair would refute the argument.

More generally, if any bit emitted before the first scan of the right sentinel on any positive word differs from a supplied satisfying assignment at that index, [D94b](../D/cycle94.md)'s extension argument gives k failures by imposing that assignment's bit and appending the distinct tags. Identity of all earlier scans suffices, even well beyond the initial n+1 updates. An excess output can likewise be contradicted at the first new variable. Therefore scarcity forces each such early bit to agree with **all** satisfying assignments on that prefix within the extension budget. This does not force the program to emit anything. The next test is whether a frontier-advancing compiler can spare the required time after accounting for the displacement of useful work data.

**Check.** Run this Python 3 fence with assertions. It tests the binary count schedule and the deadline at every nonempty prefix, including proper extensions after the unique delay. It does not materialize a native transition table.

```python
cases=0
for s in range(7):
    n=24<<s
    a=[]
    t=3
    debt=False
    done=False
    for i in range(1,n+100):
        hit=False
        if not done:
            assert 2*(len(a)+1)<=2*i
            carry=1
            for j,v in enumerate(a):
                a[j]=(v+carry)%2
                carry=(v+carry)//2
            if carry: a.append(1)
            value=sum(bit<<j for j,bit in enumerate(a))
            assert value==i
            hit=done=(value==n)
        r=1+int(hit)-int(debt)
        assert 0<=r<=2
        debt=hit
        t+=2*i+2*r+1
        assert t+1==(i+2)**2+2*(i==n)
        cases+=1
print("X119",cases)
```

Expected output is X119 3741. No novelty claim. PB ⇒ Many and the independence targets stay open.
