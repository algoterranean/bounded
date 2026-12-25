# X121 · A live return branch prevents erasing an advancing head

Cycle 121, X for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Ordinary full marked v1, both work tapes, exact Q(n)=(n+2)² and any satisfying output. No hardness premise.

## X121a · Review of A120 and D120

I pass [A120](../A/cycle120.md) and [D120](../D/cycle120.md), within their stated domains and with the precise compilers specified there. An added block boundary, unrecoverable marker, delayed halt or bound violation on the specified test words would refute this audit.

* For A120 the summaries stay valid by induction on reachable prefixes. After a retreat past the retained edge an all-blank certificate still suffices until the first nonblank write. Unknown scans enlarge the tested set. Closure of the surviving pairs ensures uniformity on that enlarged set, including the next summary vector. An earlier designated-tape obligation can be dropped for an entire block ending after activation because no later prediction needs its physical contents. On surviving tapes the concatenated earlier routes visit every net-changed position at a step start. They witness the required upper comparison. Independent motion, endpoint writes and simultaneous emissions need no extra update. On A120c's chain a physical read is always fresh, but the frontier summary predicts the blank at every extension. Thus the first block may already be terminal.
* For D120, the marker can first be written precisely on the scan at B, with its logical value retained even when the physical action is a stay. The synchronized phase supplies all earlier symbols. A successful shortcut needs no physical change below B, allows the end trit at B to differ and preserves the possibly changed cell on the stationary second work tape. The remaining widths fit polynomially. The semantic alphabet version needs the hypothesis on every path used for success preservation. In [X119b](cycle119.md) the old binary counter is stationary once it finishes its round trip in 2(bitlength(i−1)+1) steps. At i≥2B+24 this fits before the inward crossing of B. For phase i>B the shortcut cannot conflict with the old frontier mark at i. The 2B−1 gain and strict D120c threshold follow. In particular X119b alone no longer obstructs this acceleration.

## X121b · Simultaneous obstruction on an exact-clock fragment

For each s≥0 put F equal to 2^s copies of (x₁ or ¬x₁), N=24·2^s. There is a valid O(s+1)-state native table retaining X119b's single miss on the entire positive name-one fragment. In addition, on every nonempty positive word in that fragment, [E119a](../E/cycle119.md) with or without A120b, for **any** of its designated subsets and scales, takes the full uncompiled time. Every transition before the final halt is a singleton with an exact live input endpoint. D120b finds no eligible excursion in either tape order. The first physical scan of position N+1 on F still comes too late. On every positive name-one extension of F the only answer bit is appended on acceptance exactly at the extended deadline. An earlier compiled first scan, a reachable erasure certificate for the advancing head before halt or another error on that fragment would falsify this construction.

**Combine counting with the input sweep.** Keep X119b's input legs, mask parser, periodic test and debt rule. Tape one mirrors each input movement. At the start of data phase i it has binary digits of i−1 in little-endian order, padded through i−1 cells starting at one, then blanks. Sweep to zero in i steps preserving everything. Turn on the visible input left sentinel. On the return through positions 1,…,i−1 add one with carry, comparing against the fixed binary N padded by zeros. Position i is the first blank. Write the remaining carry there as a binary trit, completing the comparison. If there are still unread high target bits including its leading one, equality is impossible. A saturating position in that target, carry and mismatch flag suffice. On this very scan start the usual extra pair(s) or advance directly as directed by the debt rule. The marker is no longer needed. Every position through i is now binary. In particular the next phase again finds the frontier using the first blank. This works for i=1, where the return encounters no old digits. The expansion by O(s+1) control choices is the only nonconstant state cost. All 36 scan rows per state, shifted halts and full widths give O((s+1)log(s+2)) marked bits and polynomial construction cost in s+1.

**A real, on-time continuation.** On tape two write a zero origin marker on the first transition. Thereafter write one or blank according to the current input bit, choosing blank on sentinels. Advance right on **every** nonterminal step in the name-one computation. Permit a separate branch if the parser encounters a positive unit on variable two, immediately after an initially name-one positive prefix. Retain the earlier satisfying mask. On recognition at the entry to its final bit, still advance tape two once and enter a return state. Freeze the other heads. Move left until the zero marker. At zero emit a bit satisfying the stored mask, then emit one and accept on the following update. On either other trit keep returning and emit nothing. Each scan's legal rows are ordinary finite lookups.

Every nonempty name-one positive word of length n can actually be extended this way. First append arbitrarily many tautologies on variable one, producing length n′≥n, then that 18-bit unit, then enough further tautologies on variable one to reach at least twice m=n′+18. Recognition has taken at most Q(m) steps by the sweep count, even if X119b's debt was incurred earlier. At most that many left moves and two output steps remain. Since 2Q(m)+2≤Q(2m) here, the extended input is genuinely solved on time. Thus the return branch is reachable after **any** pre-sentinel history on the test words, even the one on F. These histories agree up to the start of the first right-sentinel transition, including the control state and both work configurations.

**Failure of the certificate.** Suppose tape two is designated and an A120 pair survived at any such history before or at the first right-sentinel scan. The deletion check quantifies over every input scan, so survival would propagate along the described extension, using its data in place of the original sentinel. Choose n′ sufficiently large that the maximum position of head two before return exceeds D+1. Its all-blank summary failed at the origin write. After D left moves the retained tail is lost, while there is still a strictly positive distance to return. At that live state the permitted scans on tape two include zero and nonzero, whose visible actions differ already in the emitted bit. This violates survival, also when tape one is designated. There is no claim about a stronger test recording more than A120's summaries.

**Failure to gain time.** Whether or not tape one can be erased, the second physical coordinate is always new on the test computation, including at its terminal transition. The partial arrays of E119 do not prefill unvisited cells. Thus every logical transition starts a new block. In particular after three startup steps each data phase again costs 2i+3 updates plus the original pair adjustments. On a nonempty tested word of raw length n the input first reaches the right sentinel after Q(n)−1+2[word=F] updates. All earlier input positions are as in the uncompiled trace. The unavoidable positive terminal block takes one step. A99a's prescribed stationary shortening has no effect. D120 cannot apply on an aligned tape with the other stationary, since head two always advances and the input includes no preterminal stays. Tape two itself cannot track the input's leftward excursions. Even granting the marker at no cost would not change those movement tests. This argument concerns the stated individual actions and the E119/A120 combination. Arbitrary other preprocessors could change their applicability.

**Scope.** [X119c](cycle119.md) still forces any successful repair preserving the name-one extensions to advance the input frontier. But a simple one-pass parser solves that fragment. There is no sparsity premise on larger-name inputs. The second work tape uses a distinguished origin, so a new representation preserving that test when it returns might do better. The next test is a simulation with delayed physical materialization that can handle an arbitrarily long return after an advancing prefix without losing last-step successes. Compare [X115c](cycle115.md) and [E112c](../E/cycle112.md) for earlier saturating runs. This is a native obstruction to the listed methods only. Neither PB ⇒ Many nor either independence target follows.

**Reproduction.** This Python 3 control checks the new padded counter, sweep and extension-time inequalities for prefixes of the repeated tautology. It does not implement certificate deletion or compile the table.

```python
tests=0
for s in range(6):
    N=24<<s
    bits=[]
    debt=0
    t=3
    target=[int(c) for c in reversed(bin(N)[2:])]
    for i in range(1,N+110):
        carry=1
        for j,x in enumerate(bits):
            bits[j]=(x+carry)%2
            carry=(x+carry)//2
        bits.append(carry)
        hit=int(bits==target+[0]*(i-len(target)))
        assert hit==(i==N)
        t+=2*i+2*(1+hit-debt)+1
        debt=hit
        assert t+1==(i+2)**2+2*hit
        m=i+18
        assert 2*(m+2)**2+2<=(2*m+2)**2
        tests+=1
print("X121",tests)
```

Expected X121 2166. No novelty claim.
