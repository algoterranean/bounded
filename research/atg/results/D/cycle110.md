# D110 · Force many errors or repeated use of old tape cells

Cycle 110. Direct external proof, with an additional formal corollary for a specified counting scheme. Use the [contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), exact [v1](../Z/cycle32.md), full marked table, all verifying assignments and inclusive Q(N)=(N+2)². No acceleration, input tags, separation, or refuter is assumed.

## D110a · Simultaneous extraction against almost monotone heads

Fix a positive integer c. On a valid q-state table e of marked length m and positive unary k put

    D = c·bitlength(m+k+2),   M = q (D+1)^4 3^(2D),
    t = (1024 M(k+2))².

For each work head its frontier is its greatest position reached so far. A step is **far** if at its start either work head is at least D positions behind its own frontier. Write s for the number of far steps and r for their number of maximal nonempty consecutive runs. These measurements do not constrain input reversals, pauses or simultaneous motion. They allow both work heads to advance arbitrarily far. Let L=bitlength(Q(N)+N+t+M+3).

There is an explicit family of 2^(2t) distinct positive formulas at a common length N=O(t²). Apart from a fraction ≤2^(−t/4), each member either truly defeats e or its successful execution satisfies

    2s + 32M L(r+1) > floor(t/4).                     (1)

Thus if every success on that family satisfies the reverse weak inequality, there are at least k genuine Q-errors within a common polynomial bound in m+k. This includes, for example, both heads staying strictly within D of their respective frontiers. More generally, even allowing s≤t/32, one needs on typical successes more than t/(256 ML)−1 distinct far runs (with slack for rounding). Whenever k genuine errors fail to exist through N, at least 1−2^(−t/4)−(k−1)2^(−2t) of the entire family consists of successes satisfying (1). A violation on any table or parameter refutes the corresponding assertion.

**Construction.** For two t-bit strings x,y use names 1 through t for z, the next t for x and the final t for y. Put the unit clauses setting x and four ternary clauses per triple forbidding the four violations of zᵢ=xᵢ XOR yᵢ on the left side of an input cut. Put the unit clauses setting y on the right. Unary names and sign-only changes make the cut and N independent of x,y. Every formula has exactly one answer, with first t bits x XOR y. This family tests arbitrary tables on a legal subset of the original inputs and requires no given solution to any hard SAT instance.

**Local summary.** On a near step each tape can be represented by its last D trits through the frontier, clipped at zero, the clipped interval length and head offset in that interval. Keep D trits with blank padding. The start state and both tapes need at most M possibilities. At a full interval, the leftmost position may still be cell zero. To remove this ambiguity use the D+1 choices for the clipped length to distinguish actual prefix lengths 1,…,D from a larger prefix. The left edge at actual length D is the origin. A right move beyond the frontier opens a blank cell and shifts the window if needed. A left move out of the stored part of a larger prefix enters a far step if the machine stays live. Thus the near transitions, including the detection of a first far step, are deterministic from this summary and the input position. No actual computational access to the hidden wall is given to the machine.

**Count crossings.** Divide the true run into near phases interleaved with far runs, allowing a final empty near phase. In each near phase there are at most 2M input-cut crossings with a live near successor. Otherwise the input position immediately after crossing (one of two), and the local summary, repeat. All further near actions would then cycle without a departure or halt. Neither elapsed time nor appended bits can influence the next action. The step causing a departure or halt belongs to its current side. This argument only concerns timed successes, for which an actual halt is required.

**Explicit code.** Divide each near phase into visits to one side, starting another visit only at a crossing with a live near successor. For each visit record the initial input position and summary, the number of updates and the initial emitted length. Each fits L bits, since t is larger than M and the trial lasts at most Q(N). Leave room for 2M+1 visits per near phase, with zero-duration unused slots. Encode r by one L-bit field, then r+1 phase records in order, each followed except the last by the start output length, emitted count and actual emitted bits of the following far run. No simulation within a far run is required. The record length is at most 2s+32ML(r+1). Pad to floor(t/4) bits when (1) fails.

The first t output positions are partitioned by these records among left visits, right visits and far runs. Supply the whole input of the side owning **more** positions (left on ties), and supply missing input bits at the positions owned by the other side. Pad this part to t+floor(t/2) bits. This convention determines both fields from the records alone. Replay every visit of the supplied side from its recorded local summary and position with the appropriate sentinel. The far-run bits are recorded literally. Each recovered z bit determines the missing input bit at that position by XOR. Therefore a deterministic decoder reconstructs x,y for every success violating (1). No replay has to combine private inputs inside a visit.

The combined fixed length is at most 2t−ceil(t/4). The number of exceptional pairs satisfies the claimed bound by injectivity. Parsing, gate construction, simulation, compression and decompression cost a polynomial in m+k. On malformed codes enforce all time and size bounds, returning a default on failure. For the monotone case r=s=0 the inequality 32ML≤t/4 follows from N≤200t² and L≤24+4 log₂ t for these t, with t=(1024 M(k+2))².

## D110b · Generation and formal scope

Generate k different pairs by fixing the first ceil(log₂ k) bits of x to successive indices and choosing all remaining bits independently and uniformly. Each chosen pair is exceptional with probability at most 2^ceil(log₂ k)·2^(−t/4). Thus the probability of any exception is ≤2k²·2^(−t/4)<1/2. Verify actual misses and the alternative (1) directly, retrying if necessary. This gives an expected polynomial time zero-error procedure for k distinct outcomes. It is not deterministic FP generation.

For the theory T=PV₁ augmented with the length form of dual weak pigeonhole for PV maps with parameters, the disjunction of k distinct witnessed outcomes as above is provable. For each fixed index slice use the decoder with the prefix removed at its output. Its input width floor(t/4)+t+floor(t/2) falls at least one below the output width 2t−ceil(log₂ k). To get a **tuple** at once, suppose every tuple of suffixes has some exceptional member. Encode the first such index, its short code and all other suffixes verbatim. This saves at least one bit even including that index, since t/4>2 ceil(log₂ k)+1. The decoder reconstructs the tuple, contradicting the stated surjection exclusion. The guarded encoding identity is verified by length induction on supplied arrays of scans, clipped windows and visits, checking distinct crossing summaries by comparing the continuation to the first halt or departure, then [PI-89](../../proofs/induction65.md) conservation. This paper argument does not assume the pigeonhole instance in bare T.

Compare [G102](../G/cycle102.md), [A108](../A/cycle108.md) and [PI-124](../../proofs/overlap109.md). Those charges can saturate during long rightward motion even on dead writes. This test applies directly to such runs with arbitrary input travel. Compare parent repository §665 on fixed-cut transcripts and [Zheng et al., abstract](https://arxiv.org/abs/2311.18220) on communication and two-way automata. Here the output is distributed across sides and the uncontrolled segments are charged explicitly. No priority claim. A machine may alternate visits beyond both frontiers' recent windows, or spend most of its time working behind one frontier. No implication PB ⇒ Many for all tables or independence follows. The next test is to charge effective information returned from old cells rather than elapsed far time.

**Finite control.** This Python 3 check tests the distributed XOR decoding identity on every three-position ownership pattern. Expected output is `D110 1728`.

```python
from itertools import product
cases=0
for own in product(range(3),repeat=3):
    side=int(own.count(1)>own.count(0))
    for x,y in product(range(8),repeat=2):
        given,other=(x,y) if not side else (y,x)
        keep=sum(1<<j for j,v in enumerate(own) if v==1-side)
        assert keep.bit_count()<=1
        explicit=other&keep
        obtained=(x^y)&~keep
        assert explicit|((given^obtained)&~keep)==other
        cases+=1
print("D110",cases)
```
