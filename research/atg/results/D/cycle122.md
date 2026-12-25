# D122 · A productive return on the second work tape

D, Cycle 122 for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md), original Q(n)=(n+2)² inclusive. Any satisfying answer. No separation premise. Paper results.

## D122a · Audit of [PI-135](../../proofs/marker121.md)

I pass the construction. A false home, a hidden update before the physical write, or an insufficient cache would refute the review.

At a left arrival at x the slot x supplies the missing logical trit x−2B. The former last cached symbol gives the current logical scan. Thus the controller may compute the entire new cache and same-step action from the incoming row. On a complete passage across [a,a+B) every edge label denotes a position strictly below a, including the farthest one a−B−1. No interior reversal or stay can change it. Any exterior descent with word W must have had an earlier ascent depositing W since the last wall reset. An intervening change to those trits would require leaving the block below its left end and crossing it again upward. Hence while the test is live no exterior W can be taken as home. A return shortcut touches only cached lower work cells, the current trit at B and the stationary second-tape trit. The actual slots below B still contain only unaltered dummies. The ending logical contents therefore fit the representation even if every lower trit changed. The skipped visit to zero permits a fresh test, with no physical reset move needed. The width estimate includes the polynomial period P and fixed 2B cache. There is no automatic uniform choice of W from one selected trace.

## D122b · Collapse a productive reverse pass by a finite transformation monoid

Fix integers a,c≥1 and valid e of marked length m with unary k≥1. Supply an explicit partition of the live states into advancing, returning and final states with an advancing start. Use the following syntactic test. Let the synchronized tape be tape one. Require the input and tape one to prescribe equal directions without right moves at the right sentinel on relevant rows.

* In the advancing phase consult only rows reading blank on tape two. Every nonhalting transition moves tape two right and enters any of the three phases. It may write any trit and emit. In particular it can enter the return phase after writing the initial cell.
* In the return phase a continuing return row moves tape two left, emits nothing and holds input and tape one fixed. Either work trit can change. Every other return row halts or enters the final phase with arbitrary legal synchronized actions including an emission.
* In the final phase all rows enter final states or halt. Their actions and destination apart from tape-two writes and moves are independent of its scan. Tape one and the input remain synchronized.

There is a further explicit bounded-size test below. On passing both tests an FP recompiler preserves every halting output and verdict. It simulates the advance with no physical use of tape two, and the return, if present, in one update. Thus [PI-135](../../proofs/marker121.md) on the resulting table can take its synchronized shortcuts even on long advancing stretches where all previously written trits may affect a future return. On test failure copy e. A disagreement in the final verdict or output, an uncharged action or superpolynomial table cost refutes the corresponding statement.

**Composition.** Use as domain all triples of a return state, frozen input scan and current tape-one trit. Adjoin absorbing results giving the complete final action on the visible tapes including destination, output and both input and tape-one actions. For a tape-two trit z let T_z apply one return row. A continuing row updates the triple. An exit gives its absorbing result. Already absorbed values stay fixed. The transformation for a run down a non-origin interval is the product of its cell transformations in the order in which the return encounters them. Its tape-two writes can be ignored because no non-origin cell is reread.

Enumerate from the identity by adjoining T_z on the right under function composition. Stop and fail the test as soon as there are more than (m+k+2)^a transformations. Otherwise the search ends with a closed list. It costs polynomial time even on failure, using explicit polynomial-length maps and pairwise comparisons. Compare the ordinary transition monoid in [Automata Theory §2.5](https://archive.model.in.tum.de/um/courses/auto/ws1314/script/autonotes.pdf#page=25). A general monoid of maps need not pass this test.

During the advance store the origin trit separately on its first write. For the subsequent writes z₁,…,zᵣ retain

    H = T_{z₁} ∘ … ∘ T_{zᵣ}.

The reverse pass will encounter zᵣ first. Thus a new advancing write z changes H to H ∘ T_z by one table lookup on that same update. Keep the actual second tape stationary blank. On entering a return state the logical second head scans the fresh blank beyond the written prefix. Apply T_blank, then H, and if still live process the remembered origin. A continuing row at the origin stays there by clipping, so include the updated origin trit in this final calculation. Follow this finite process to exit or a repeated triple with the same origin trit. A repeat can be simulated by a silent stationary loop. For a halting source this cannot occur. All of this computation is precomputed for the dispatch row, including the actual input and work-one scans then available. Execute the resulting action on the very first return transition. Any earlier writes to the stationary tape-one cell are superseded by this exit write. Every omitted return transition was silent. In final mode ignore tape two forever. Even an immediate return halt with one last emitted bit is exact.

The partition checks, enumeration, construction of all 36 scan rows per state, widths including shifted halts and PI-135 composition are polynomial in m+k at fixed powers. For an original halting trace of t steps with r return transitions and u eligible PI-135 skips on the intermediate trace, the combined time is exactly

    t − max(0,r−1) − (2B−1)u.

Take B=c·bitlength(m+k+2) using the original m. The parameter remains logarithmic in the construction inputs. The monoid invariant follows by induction over actual advancing writes. The return evaluation agrees by induction over the reversed cells with early absorption. On supplied polynomial-length traces these are length inductions on explicit arrays, allowing [PI-89](../../proofs/induction65.md) conservation for the guarded result. No monoid-size theorem about unknown machines is required. An example of real dependence on every written bit uses binary data and an origin marker, accumulating parity before a one-bit final output. Unlike deleting the advance as irrelevant, this representation retains exactly the effect of this return on all entry triples.

## D122c · Defeating [X121b](../X/cycle121.md)

Use X121b with its unused rows filled by synchronized rejecting halts. The branch recognizing the variable-two unit may keep both visible heads fixed on transfer. The return has a constant-size controller, walks left through nonzero trits and emits at the zero marker, then emits the second bit in a tape-two-independent final state. Its monoid is bounded by an absolute constant, hence passes for a sufficiently large fixed a. Both work tapes are genuinely used by the original branch. Apply D122b with c=100, P=2B+1, and W a blank followed by B−1 copies of one. Here one is the binary trit, distinct from blank.

In phase i all cells one through i−1 of tape one are binary. For every complete outward crossing of an exterior block a≥B+P, its labels refer to positive logical indices from a−2B through a−B−1. They have already been filled by the padded counter at those positions. Thus W is absent on every such crossing, even when the binary values change on each sweep. The omission of blank here concerns only those *written counter digits*, not the unbounded exterior tape.

For each i≥2B on a positive name-one input the excursion from B down to zero and back starts upon the inward return across the home block. Its counter actions can write at all lower positions. They are silent and tape two is now physically stationary. Hence u≥N−2B+1 on every such word of raw length N≥2B. The original halt is by Q(N)+2, accounting for the exceptional word. With h=24+9 ceil(log₂(2k)) and N≥10B+100,

    (2B−1)(N−2B+1) > 2h(N+2)+2

since h≤B/2. The composed program therefore beats Q(N−h) on the whole stated long fragment, including F when long. It also preserves the accessible productive branch on other inputs. No restriction on positive challenges enters the success-preservation proof.

This overcomes the specific obstruction to [D120](cycle120.md), [E119](../E/cycle119.md) and [A120](../A/cycle120.md). It leaves unrestricted post-return interaction open. In particular, moving another head while processing the reversed stream or emitting arbitrarily many bits there is beyond this test. One next test is to bound the set of distinct future effects on each advancing prefix without a small monoid for every possible sequence. [PI-132](../../proofs/original117.md) can use this safe recompiler under its separate PB, FP and verified premises. No general PB ⇒ Many or independence conclusion follows.

**Finite control.** This checks reverse composition for all words through length six with a noncommuting pair and an absorbing value. It also checks the numerical gain. It does not certify the native compiler.

```python
from itertools import product
ops=((1,0,2,3),(0,2,1,3),(3,1,2,3))
checks=0
for n in range(7):
    for word in product(range(3),repeat=n):
        H=tuple(range(4))
        for z in word:
            H=tuple(H[v] for v in ops[z])
        for state in range(4):
            v=state
            for z in reversed(word):
                v=ops[z][v]
            assert v==H[state]
            checks+=1
for z in range(4,512):
    B=100*z.bit_length()
    h=24+9*(2*z-1).bit_length()
    N=10*B+100
    assert (2*B-1)*(N-2*B+1)>2*h*(N+2)+2
    checks+=1
print("D122",checks)
```

Expected D122 4880. No priority claim.
