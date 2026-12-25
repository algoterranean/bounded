# R137 · Group validation during returns that the program already makes

R, Cycle 137, for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md), T theory universal PV₁, inclusive Q(n)=(n+2)², arbitrary satisfying outputs. No separation hypothesis. Paper arguments.

## R137a · Independent audit of PI-145

I pass the proposed result under the following timing conventions. In particular there is no native test for whether the remaining budget suffices. If the compiler knows a verifying candidate compatible with the current emissions at a permitted report scan, it always finishes it. A counterexample would be a false report on a positive input, a lost success by Q, or a covered and timely missed word left unrepaired.

* Let B be [PI-118](../../proofs/unknown95.md)'s provisional sparse list of actual misses. For each F∈B reaching the first right-sentinel scan through Q, record n and t, the number of completed updates before that scan, by external simulation. Choose a prime p separating distinct such pairs by their joint residues. One nonzero coordinate difference per unequal pair suffices. With <k² differences of bitlength O(log(b+2)), [Z115b](../Z/cycle115.md)'s prime count gives p polynomial in k and log(b+2), for horizon b. Track input displacement from the left sentinel correcting actual stalls, and elapsed updates, modulo p. At first right-sentinel scan subtract one from displacement for n. The simultaneous classifier needs O(p²) possibilities. Only the assignment on the known list matters. A collision elsewhere never licenses a report without full validation.
* Select ≤g candidates for that pair, g=bitlength(z) with z bounding the unary data. Use the global candidate output trie from the start and track the true maximum name v with overflow above the supplied M. On an overflow or a failed output edge the intervention may be disabled. Include all logical emissions up to the instant of the report. In particular emissions on the first right-sentinel scan **do** count before the later report. At the report scan itself, replace the simulated action before any output, move, write or halt of that row. Pre-sentinel conflict gives genuine errors by [PI-134](../../proofs/passive120.md). A later conflict need not do so, and can obstruct recovery.
* Reverse [R120](cycle120.md)'s token parser by exchanging entry sides and report directions, reading each token's bits back into their original order. On the backward crossing of a clause close begin an empty OR mask. A backward terminator starts a literal, at which time its sign is still unknown. Count backward strokes positively, forward strokes negatively. At a completed backward sign, the known count and that sign together give the truth mask. Clear a literal at either sign or terminator crossing, restarting only on a backward terminator. A backward open with active clause intersects the global survivor set. Both delimiter types clear the clause, restarting only on a backward close. Partial exits on the entering side do not finish a literal or clause. Complete recrossings repeat idempotent operations. A full reverse passage between walls includes a complete backward crossing of each clause and of every one of its literals.
* The last token passage is recorded on the step arriving at the left sentinel. A report on the sentinel requires a live state there. With s completed updates and l bits already printed, the finish time is s+max(1,v−l), with l≤v. A halt on the incoming step leaves no scan. Arrival after Q completed updates is also too late. Arrival after Q−1 allows an empty finish or the final required bit. The time is minimal for a still-live success, so a report preserves every prior on-time success. This also handles the empty conjunction. After abstention, retain the original action on that very scan and, if needed, begin the next group on the opposite traversal. The trie must cover every future group. The earliest compatible report finishes no later than any later compatible one, since s−l never decreases. Additional groups cost one index and complete wall passages with no added motions.
* The number of candidates may exceed g across classes. Each group uses 2^O(g) mask states and the union trie has polynomial size when all groups and M have polynomial bounds. Explicit table widths, all 36 rows and shifted halts are polynomial. Fix the size allowance before b, as in [PI-132](../../proofs/original117.md), absorbing powers of log(b+2). Compilation may read B even though B's full input words do not fit in control. The candidate choice has to be supplied or effectively obtainable for an FP version. Simply positing a small cover gives no such algorithm. The B witnesses themselves suffice when arranged into enough groups with the stated timing and compatibility.

## R137b · A partial return suffices across arbitrarily many wide clauses

Fix a positive constant d. On B and a candidate list as above, label clauses A if width ≤d, B* if wider. Include a virtual A immediately before the first clause. A run is a maximal consecutive string of B* clauses. Fix a unary bound D≥1. There is a compiler preserving all on-time successes of c (take c=e, or a specified success-preserving recompiler). With at most D runs it can check the first selected group on the following **earlier** scan, with the same compatibility and timing requirements as R137a.

* With no wide clause, use the first right-sentinel scan.
* Otherwise, after that scan wait for a complete traversal from the right through the first wide clause and then through the A clause immediately preceding it. Use the next scan, including a scan on any ordinary data bit. If that A was virtual use the first left-sentinel scan.

Arbitrary intermediate reversals are permitted. For example a long bounded-width prefix followed by one contiguous block of wide clauses costs D=1 even when the suffix alone realizes exponentially many OR masks. The bulk of the prefix never needs a second visit. A false report or need for a state count depending on the number of wide clauses with D fixed would refute the assertion.

**First pass.** Validate every narrow clause passively on all supplied rows, leaving wide clauses out of the intersection. Use R120's sparse dictionary of survivor sets from the listed words after deleting their wide clauses. There are ≤1+|B|r such sets for r total candidate rows. Until a clause proves wide, at most d distinct literal positions need contribute to its union. The masks are generated by at most d of 2M possible signed literals. Missing lookup disables reporting. For the width test count net sign crossings from the entrance of an active clause, in the direction of that entrance. Latch wide at depth d+1 and suppress further mask operations on this clause until exit. A reversal may lower the current depth, but seeing depth d+1 certifies width>d. Without latching, all complete literal positions seen before a turnaround still lie in the same initial d positions. Apply the intersection only on complete forward departure of an unlatched clause. Track the maximum separately over all literals whether or not their clause is wide. Hence at the first right scan the exact narrow-only survivor set is available on listed inputs within M, and is sound whenever enabled off-list.

**Counting runs exactly.** Use both orientations of the width monitor, resetting on exits and counting a label only on a complete through-passage of a clause. The resulting events are a nearest-neighbor walk between clause boundaries, with possible delays. Start with a virtual forward A event. Add one for successive forward events A,B*. Subtract one for successive backward events B*,A. All other successive event pairs contribute zero. At the actual left sentinel supply a virtual backward A after reaching it from the data, followed by a virtual forward A on departure back into the word. The virtual events can be placed on the same native scans that test the wall. Repeated sentinel stays make no contribution. A bounce to the right through the first clause after a left-sentinel arrival starts with the same virtual A convention.

To check the counter, fix one adjacent pair A,B*. Its contribution switches on after passage through both toward the right, and off after passage through both toward the left. Until the opposite passage, recrossing only one of its clauses cannot switch it again. This follows because two consecutive full crossings of a given clause in the same direction require a complete opposite crossing between them. At the first right scan every pair is on. No pair lies to the right of the virtual last endpoint. During the subsequent return the first moment at which all pairs are off is the stated boundary just after the A preceding the first wide clause has been crossed backwards. A crossing of that A after the right scan requires a complete descent across every later pair. Disabling on counter overflow above D is therefore safe, even on arbitrary oscillating paths. For the virtual first pair use the wall scan directly.

**Earlier dispatch.** On the return validate the selected g rows exactly by R137a. Intersect them with the saved narrow-clause and output constraints. When the counter first reaches zero all wide clauses have been checked. Rechecking some narrow clauses makes no difference. Give a compatible report priority, beginning on the scan specified above. If a group fails to report, subsequent complete wall passes may test further groups as in R137a. Keep a separate bit indicating that no earlier partial report test is pending.

**Transfer.** Under PB use the PI-118 guard on the original e with cutoff b and a preassigned table allowance polynomial in z, D and log(b+2). Require r polynomial in z, the number of groups bounded in advance, and M included in z. Apply PB to this one guarded table. An actual miss on a word outside the provisional list gives the batch, since the table preserves all successes of c and hence of e. Otherwise there is a genuine listed error escaping this criterion, including overflow, lack of timely traversal, lack of compatible coverage or a pre-report halt. With a chosen grouping and an FP selector the same argument constructs the alternative. For a verified selector require the group choice to be verified as well. Induction on explicit crossing records and survivor masks, with one ghost bit per actual A,B* interface for the counter proof, gives the guarded identities as in [PI-89](../../proofs/induction65.md). The ghost records are proof data only. The count, one prior event, mask states and the suspended table fit polynomially with all scan rows, destination widths and the full marked bit charged.

**A separating test.** In [G122b](../G/cycle122.md) with k≥4 place the header's clause z OR all x last in the header. Just before it insert a tautology on x₁, and precede the header by as many copies of this tautology as desired. With d=3 only one run is wide, containing that final header clause and all the key clauses. Keep the selector at the end. As i varies its unary x_i makes total lengths distinct. A single first-scan pass with no work, followed by reversal and rejection on the scan immediately after the first narrow clause crossed backwards following a wide clause, is a fixed-size native c. Its width test needs only saturation at four. It never comes back to the left sentinel on these words. The unchanged G122 crossed-prefix argument still needs 2^k states for a sound passive intervention at first right scan. R137b with D=1 separates the k lengths, tests one witness per class on return and solves the entire list, since the raw traversal and answer chain take at most 2(n+2)+v updates. This is an observer separation on a supplied family. It asserts no near-perfect solver.

**Checks.** Python 3 exhausts bounded clause walks with reversals. Include the virtual initial A as a real first edge for this abstract test. A counter error on a partial turn, premature zero or wrong passage charge would refute the argument. The first timing and compatibility obligations remain open. This approach differs from [R129](cycle129.md)'s paid reread. It uses only the actual unmodified walk. No novelty or independence assertion.

```python
from itertools import product
checks=0
for n in range(1,7):
    for bits in product((0,1),repeat=n):
        labels=(0,)+bits
        pairs=[i for i in range(n) if labels[i:i+2]==(0,1)]
        for moves in product((-1,1),repeat=7):
            pos=cnt=0
            prev=None
            reached=False
            for d in (1,)*(n+1)+moves:
                nxt=pos+d
                if not 0<=nxt<=n+1: continue
                row=(d,labels[min(pos,nxt)])
                if (prev,row)==((1,0),(1,1)): cnt+=1
                if (prev,row)==((-1,1),(-1,0)): cnt-=1
                pos,prev=nxt,row
                assert 0<=cnt<=len(pairs)
                if pos==n+1:
                    reached=True
                    assert cnt==len(pairs)
                if reached and cnt==0 and pairs:
                    assert pos<=pairs[0]+1
                    break
                checks+=1
print("R137",checks)
```

Expected R137 178061.
