# E48 · A native total solver throughout one polynomial interval

Cycle 48, E with PI. Revision 1 for independent review. Use the original [v1](../../Geometry_and_Independence.tex), [contract](../../baseline/Track_A/WORK_ORDERS.md), [L22](../L/cycle22.md), [PI-53](../../proofs/robust44.md), [PI-54](../../proofs/total44.md) and the small-parameter specialization in [E46c](cycle46.md). No separation assumption. The final device is an actual v1 table with the original two work tapes, three work symbols, 36 rows per state, raw header and inclusive deadline.

## E48a · Statement

Fix rational ε>0 and 0<δ≤1/2. There is a model of T₀, hence also of V⁰, satisfying

    ∀a ∃n>a ∃valid E of raw length ≤n^(1+ε)
      ∀raw F with n^(1/2+δ)≤r=|F|≤n
        ∃Z full v1 trace at T=(r+2)²
          [halted by T, and if accepting the emitted answer verifies F,
           and ∀b (A(F,b) → accepting)].

Clear denominators by fixed powers. Use arbitrary marked F, including malformed formulas. The trace uses F as raw input, e.g. extracting from a marked pair with empty assignment field. The universal b in the last line ranges over internal strings, with A the original verification test. The table receives only F. All acceptance answers are permitted. The negation states that above some internal floor each allowed table fails the indicated requirement somewhere in the interval. A proof of this negation in T₀ or V⁰ would falsify the construction. The upper endpoint may be required divisible by three. This does not supply a native program for all lengths or a single program solving arbitrarily many disjoint intervals.

## Bank and encoding

Work in a fixed finite fragment with J calls at a scale n. Put μ=min(δ,ε), λ=μ/10. Use one distinct physical table of running states per logical slot, all as disjoint regions in one v1 program. Reserve a primary and backup at each node of the depth-J binary tree of PI-54. Each slot has L=2^h the least power of two ≥2n+2 plaintext bits. Use b a power of two comparable to L^λ, ℓ=log₂ b. Put b chunks, d fixed boards per chunk where dλ/2>2, L groups per board, G=b² fair bits per group. Each of the H=ℓ+dh header bits has W=Lb² independent fair bits. The header consists of a chunk c and one shift s_j per board j=0,…,d−1. Its bits are XORs of their W-bit pools. The plaintext bit x is the XOR of the d group parities at addresses (c,j,(x+s_j) mod L). Only the selected chunk is scanned. The program stores the raw bits by transition choices at fixed state addresses. Each control copy of a raw bit uses the same logical variable.

For primary plaintext use x=0 active, x=1 decision. Beginning at x=2, successive pairs give (present, data) for each of the n input positions, padding beyond r by (0,0), then any remaining pairs (0,0). This is injective on words of length ≤n. For backup plaintext use pairs beginning at x=0 with the same convention for the output assignment, padded to L. Every verifying answer has length ≤r. Encoding and projection are shallow. Inactive primary tags never match. The decision flag selects the child on nonmatch. Stop on a match, rejecting for flag zero and reading that node's backup for flag one. Exhaustion rejects. The computation never reads any backup on the rejection path. It never reads a descendant slot on a matched path.

The small-parameter proof in E46c applies also to L=Θ(n). Explicitly leave stars at rate b^(−1/2), choose k with kλ>3 and τ>0 with kτ<λ/4. Restrict the smaller parameter and reply budgets to L^(τ/2). Depth t=ceil(L^τ) beats the frozen tuple count by [criticality](../../proofs/criticality.md). PI-53's local probes through k−1 discrepancies mark O(L t^k)=o(L b^(1/2)) bits. Each group has Ω(b^(3/2)) stars and each header has Ω(Lb^(3/2)) stars except on a vanishing event. Some chunk has ≤L/√b spoiled groups and shifts with a clean group at every position, by Lb^(−d/2)<1. Each header still has ample unmarked stars. With one independent toggle per disagreeing pool the k-discrepancy bound per monitored bit is O((t/b^(3/2))^k)=o(1/L). Amplify with L² trials on the original frozen replies. The simultaneous PI-53 property holds for each edit, preserving a single change per pool even on the fallback. A primary's two alternative versions are separate choices on the same original, not two changes to one pool.

## Native schedule

Tapes A and B start at cell zero. The input begins on the left sentinel. A holds a little-endian h-bit cursor and B the ℓ chunk bits followed by d blocks of h little-endian shift bits. Work heads return to zero between phases. These entries are written afresh on every slot. There is no additional address storage.

1. Write h zeros on A using h right-moving and h left-return transitions. The head is back at zero. Load B from the H consecutive header pools. Each pool uses W successive states with one copy per running parity and constant control flags. Keep all heads still until the last bit of the pool. The transition there writes its final XOR on B and moves B right. Enter the next pool with parity zero. After H pools return B left H steps. A primary advances the input once from the left sentinel to position one. A backup may keep it stationary.
2. For each cursor x=0,…,L−1 take the boards in order. Maintain one combined parity bit, reset before each x. For a board j read the ℓ chunk bits in ℓ rightward B moves, keeping A still. Use a binary state tree of prefixes. Skip jh B positions with a fixed chain for each completed chunk, reaching shift j. Now scan A and B together to the right for h steps. Branch into the address tree by successive low bits of x+s_j, carrying one binary carry (initially zero). Discard overflow. Each state involves a prefix of the sum, the chunk and the carry. No independent copy indexed by x or by the full shift occurs. At the leaf enter the addressed chain of exactly G transitions, one per raw bit, all heads stationary. Toggle the combined parity as indicated by the current bit. Merge the chains after their final bit. Return both heads by ℓ+(j+1)h transitions, moving A left only on the first h. All reads preserve work symbols. The resulting board time is exactly 2(ℓ+(j+1)h)+G, even at the final board.
3. Spend one stationary update of the work tapes after the boards. For a primary store activation and decision on the first two iterations. Thereafter compare even plaintext positions against the presence of an input bit and odd positions against the current input bit or zero on the right sentinel. On an odd data update advance once only if an input bit was scanned. Maintain an equality flag by conjunction. Store the phase by fixed states for the first two positions and alternating mask and data thereafter. The head is on the right sentinel at the end for all r≤n. For a backup use alternating phases from the start. Keep permission to emit while mask bits are one, clearing it permanently at the first zero. On a data update append the computed bit if permission holds. This implements the exact word even for length zero. Unnormalized masks still have a deterministic prefix behavior.
4. Increment A in h right-moving transitions followed by h left-return transitions using a carry initialized to one. Keep overflow until the last return step. On overflow exit the slot, otherwise continue at the first board. In particular all iterations take the same time. On primary nonmatch and an available child, move left from the right sentinel until reaching the left sentinel (r+1 moves and one dispatch test) and begin that child's primary. On an accepting match enter the backup. Halt in acceptance after its emission, in rejection on a rejecting match or on exhaustion. Fixed dispatch transitions add at most an absolute constant per slot.

All operations specify legitimate rows for each possible scan. Use disjoint phase ordinals with initial state zero, arbitrary fixed enumeration of the finite flags, and unrolled position numbers within every chain. Unexpected symbols and unused rows may reject. All work moves and optional output commands are among the original two-bit fields. The description's dependence on raw bits is by selection between two known transition rows per such flag copy. Neither placement of states nor allocation of the trie depends on their values.

## Costs

The header uses O(HW) states. The board trees and skips use O_d(bL+bh) states, and group chains use O_d(bLG). The remaining phases use O_d(H+h+1) states. Keep just constantly many versions for phase, flags and carry, never a Cartesian product of pool length and cursor. The unrolled child structure costs a constant depending on J. Thus

    q = O_{J,d}(Lb³+Lb² log L),
    raw length = q+1+36q(ceil(log₂(q+2))+12)
               = O_{J,d}(n^(1+3λ) log² n) ≤ n^(1+ε)

eventually. Markers are additional logical fields only. A path visits at most J primaries and one backup. The time per slot is bounded by

    2h + HW + H + O(1) + r+2
      + L (1+2h+∑_{0≤j<d} (G+2(ℓ+(j+1)h))).

This is O_d(n^(1+2λ) log n) including input movements, which for fixed J is eventually below n^(1+2δ)≤(r+2)² on the interval. The two work tapes use O_d(log n) visited cells each. Output is append-only and no output occurs before a backup. All setup and retrieval work is included. Constants depending on the fragment are absorbed strictly by the positive exponent slack.

## Full native wire and tableau synthesis

With originals of a processed slot fixed, each header pool and each group prefix parity is its fixed prefix parity toggled by the OR of edit indicators inside that prefix. There is at most one such edit per logical pool. This works for every row through all G or W positions, including on recomputed residual inputs. Header digits and partial header loads are thus shallow. The entire header is O_d(log n) bits, so every chunk, shift, group, sum prefix, carry and partial combined parity can be selected by polynomial tabulation, using d constant. All physical control copies are accounted for by those same indicators.

For a fixed entry time derive the cursor and microphase by the displayed slot durations. During increment the low digits already visited are the low digits of x+1, all higher ones those of x, with carry one exactly after an all-one prefix. During header loading B retains old cells until overwritten, and likewise A during initialization. The first slot starts with blanks. Work head positions are fixed sweeps and stalls. Input position during a data or mask pair with index i starting at zero is min(1+i,r+1), with clipping after each data step. Equality is an AND of all comparisons already completed. Emission permission is the AND of masks seen so far. The output length is the lesser of the number of data positions processed and the index of the first zero mask, defaulting to the number of pairs. Find that index by direct range tests. Output bits through this length are the decoded odd positions, padded by zeros thereafter. Thus no data-dependent rank or sum is needed.

The finitely many slot path choices are multiplexed on the actual comparison and decision tests. Variable length r, rewind times and total halt time may be handled by parallel enumeration over all r≤n. At each time these prescriptions supply every state and head indicator, work symbol, and output field of [L22](../L/cycle22.md), with a fixed binary-width table for q, marked control and zero unused entries. Freeze the halt through inclusive T. Dependence on earlier tapes is a fixed composition. For provisional histories simulate just the processed prefix and default on reaching an uninstalled node. Successful prefix queries stop before that point. Unprocessed row bits remain visible in the raw program but no partial parity of an unvisited group must be supplied. This distinguishes the native evaluation from a circuit requiring masks on every unused branch.

## Integration

Use n_i=3Q^(K^i) with K sufficiently large to fit every smaller program and normalized reply into the L^(τ/2) budget. This is possible with K fixed since the L22 rectangle and static fields have a fixed polynomial bound in n when q≤n². Guard all inactive calls by interval membership and valid framing, using the fixed default outside the interval. An internal assignment yields a canonical padded backup and vice versa by bounded tests. The terminal test on rejection is exactly A(F,b), including malformed words.

PI-54's child order, branch replay and guards depend only on the physical prefix answers having shallow synthesis and the injective key. All normalized words through a prefix cost O_J(L) bits. Earlier accepted answers have the stored verifying output and exact native trace. A repeated key stops at its first occurrence. The alternate primary needs no backup trace until promoted. The rejecting subtree can remain physically present in the alternate raw table because the native run never reaches it. All scheduled updates on the selected path are independent of unvisited state contents. Thus the substitution proof carries the full canonical trace as the oracle reply, using the emitted prefix as its witness. Compactness and the old bounded-test absoluteness give the stated simultaneous model. The count of levels inside any one circuit or machine is fixed only per finite fragment.

No conclusion here supplies success on words shorter than n^(1/2+δ), a table cofinal at a superlinear formula horizon in raw program size, H40-SQUARE, or NoRef₂. A next falsification test is a shorter word forcing the header scan beyond its inclusive deadline. The n b² header width is the direct obstacle at the uninflated square-root floor.

## E48b · The opposite model and the endpoint guard

Impose 3|n on the upper endpoint in E48a. Its cofinal assertion and its negation are both unprovable over T₀ and V⁰, assuming the preceding construction passes review. For the other model take [L39a](../L/cycle39.md) with H(m)=m, and use m=n and the internal singleton list containing the proposed E. L39a permits any internal program length. It gives a marked good pair at length exactly n with no successful trace. Its supplied assignment forces acceptance in E48a, producing a verifying output and the required contradiction. Changing the supplied pair field cannot change the execution on F since L22 checks that field only through the extracted F and the formula length. Thus even the weaker assertion requiring only a successful trace on each internally witnessed input in the interval is independent, as is the endpoint-only assertion. The two models do not decide ordinary truth.

If δ<1/2, the divisibility guard may be omitted. For n sufficiently large the greatest multiple of three ≤n is still in the interval, and its magnitude is above the L39a threshold. At δ=1/2 the guard matters. Without it infinitely many lengths have no well-formed word and the constant rejecting table with its bounded-test frozen trace suffices there. This is why E48a alone, which is a consistency statement, leaves the guard optional.

## Reproduction

Use python3 -B verify.py --lean for the inherited controls. The following finite test checks key serialization, input cursor clipping and the trie sum carry. It prints 3724 and does not establish the asymptotic proof.

```python
from itertools import product
calls=0
for n in range(1,7):
    L=1<<(2*n+1).bit_length()
    for r in range(n+1):
        for F in product((0,1),repeat=r):
            key=tuple(v for i in range(n) for v in (i<r,F[i] if i<r else 0))
            k=1
            got=[]
            for x in range(2,L):
                data=k<=r
                if x%2:
                    got.append(F[k-1] if data else 0)
                    k+=int(data)
                else:
                    got.append(int(data))
            assert k==r+1 and tuple(got[:2*n])==key and not any(got[2*n:])
            for shift in range(L):
                for x in range(L):
                    addr,carry=0,0
                    for j in range(L.bit_length()-1):
                        t=(x>>j&1)+(shift>>j&1)+carry
                        addr|=(t&1)<<j
                        carry=t>>1
                    assert addr==(x+shift)%L
                calls+=1
print(calls)
```
