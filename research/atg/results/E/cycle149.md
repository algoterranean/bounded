# E149 · Full-speed input can require extra work signals

Cycle 149. E for X and PI review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md). Mathematical submissions. No hardness assumption.

## E149a · Count exceptions to a predicted work scan

Fix k≥1 unary. Let U be **any** one of the [A99a](../A/cycle99.md) tautology tags used with 2k choices and length h=24+9 ceil(log₂(2k)). Put N=rh and d=N+1 for U repeated r times. The following fixed valid table e succeeds at the last update on every such word, emitting just 1 on halt.

Use the [E112c](cycle112.md) clock. Make d+2 full input passes, initially going right. Turn directly at the sentinels. On pass one move work one right every step, writing a one at the origin and leaving blanks elsewhere. On each subsequent departure from an input sentinel, if work one scans blank move it left once, otherwise stay and flag the last pass. On data scans after pass one hold work one. Preserve the symbol on all these actions. Thus the subsequent pass starts see positions d,d−1,…,0. Halt at the endpoint of the flagged pass. Work two can move right on every update preserving every blank. The time is (d+2)d+1=Q(N). There are no wall tests beyond visible scans. The complete answer has the required width one and satisfies all clauses. All unused rows can reject legally.

Consider any native compiler output for e,k with the following extra **simulation property** on the tested word. Each physical transition can be annotated by a string of at most L≥1 logical input scans determined by its current finite state and scanned symbols. Concatenation gives the exact input scan stream of e through halt, including sentinel identities. These annotations are mathematical labels, without a free channel to the program. They can record dispatches skipping many logical steps. Include any finite observer that reconstructs the annotations in the state. Allow arbitrary physical work motion, encoding and initialization charged from the native start.

Fix any finite predictor of the currently scanned pair of work trits. It knows the control state and physical input symbol, and updates after each action using all three scans. Include predictor memory in the S states of the resulting product. Let a count physical actions on which the prediction is wrong. A predictor that changes its guess once suffices below. Define

    H = S h + 2,    J = (H+2)²,    C = (S+4)(J+2H+4).

For d>LC+(h−1)² the total physical time T satisfies

    T ≥ d(d+2−2a).

In particular T≤Q(N−h) requires a≥h. A correct annotation violating this bound for any such parameters would falsify the theorem. There is no restriction on what happens on a prediction error, except the same native head speeds and annotation limit. The size threshold uses the full augmented state count, so the argument makes no inference when the input is below it.

**Proof.** Mark every physical action annotated with a logical sentinel scan. There are d+3 marks. The logical scans are separated by exactly d indices and d>L. Between two marked actions, inclusive, at least d+1 annotation symbols must be produced. In particular two marks cannot fit in C actions.

Remove the a exceptional actions, leaving at most a+1 segments. Each lost action removes at most one mark. Within a segment, the augmented controller's state and input scan determine its annotation, next state and physical input motion. This holds regardless of the actual work contents beyond the two predicted trits.

1. In any run of interior physical scans the pair of state and coordinate modulo h determines all actions up to the next physical sentinel, as long as prediction holds. No marked action can end an uninterrupted stretch of H interior scans in a segment. Otherwise some pair in that stretch repeats. Copy the actions from the second occurrence through the mark back to the first occurrence. Both copies lie inside the stretch and use identical predicted scans, so an earlier mark lies within H actions, impossible.
2. Two consecutive physical scans of the same sentinel, with no physical sentinel between, in a segment are separated by at most J actions. For an immediate stay this is direct. Otherwise measure distance from that sentinel. In the intervening interior walk either the state-residue pair never repeats, or it first repeats after at most Sh steps. In the latter case the repeating motion cannot have nonnegative net displacement in this distance. Its first traversal avoided distance zero and all further complete or partial copies then avoid zero, contrary to return without hitting the opposite wall. For a negative displacement the initial transient plus first cycle has length at most Sh+1, and subsequent copies cannot increase the maximum distance. Each further copy until the return decreases the starting distance by at least one. At most Sh+2 further copies including any partial one suffice, giving the stated J bound.
3. For counting, discard marks in the interval from each exceptional action through H actions later. This loses at most a marks because each such interval contains at most one. Every remaining mark has an anchor, the latest physical sentinel scan at or before it within H actions in its own segment. This follows by step 1, since the very first physical scan is a sentinel and a retained mark after an exception has more than H steps of separation from it. Two successive retained marks **in the same segment** have strictly ordered anchors. If their anchors have no complete physical traversal between them, all visits from the first anchor up to the second are to the same sentinel. If there are more than S visits, among the last S+1 two have identical augmented state. Follow the second occurrence to the second mark and compare with the first occurrence. These two physical paths have identical starting position and deterministic predicted scans. They give two marks within SJ+H+1 actions, impossible. If there are at most S visits, step 2 puts both retained marks within SJ+H+1 actions directly. Thus a complete traversal of at least d steps intervenes. Different consecutive pairs charge disjoint anchor intervals.

There are at least d+3−a retained marks in at most a+1 segments. This gives the claimed time. If a≤h−1 then d(d+2−2a)−Q(N−h)≥2d−(h−1)²>0. Equality at the native deadline counts as success.

## E149b · Scope and a semantic escape

In particular a controller that only sees the logical work scans, initially blank until work one returns to its origin, needs only one prediction error when the work service supplies the pair literally. More precisely the one read at zero persists through the last pass, but its value is predictable from finite control after its first appearance. The initial origin write itself reads blank. A literal controller with one logical step per action outside input folding sees that same one on the last pass. Predict it forever after the first mismatch. More generally a finite dispatch driven by the sequence of logical work scans can predict the all-blank prefix then all ones on work one after the change, with a single exceptional dispatch, provided its state transition and annotation are deterministic under that predicted stream. The proof of E149a uses only this determinism on the nonexceptional actions. Thus finite input folding alone of this type cannot pay the gap here, even if allowed arbitrarily many fixed finite states. In particular [E128a](cycle128.md) has only that stream and a finite table of stationary shortcut expansions on halting runs. One can also leave work two stationary for this example.

This obstruction concerns materializing scans. A direct recompiler for e can instead halt and emit 1 on the first step on **all** inputs. It preserves every answer and verdict of e, including on other inputs, since e never does anything else at termination. It loses no on-time success. For k fixed and r sufficiently large it pays the whole requested gap on the test data. This checks that the obstruction is genuine for the proposed route and cannot be transferred to every alternative implementation. The choice of these powers as actual selected partners is unproved.

**Cost and review.** The source and semantic replacement are fixed tables, including the q header, all 36 rows per state, both halts and new widths. S,L are fixed before r. All movements, preparation, output and halt count in T. No advice, PB or refuter premise enters. Compare E112c for the clock, E128a for folding, [PI-146](../../proofs/funded139.md) for independent work service and the parent fixed-clock note §6 for different model quantifiers. The gap for bounded streams uses periodic physical data and two kinds of sentinel, without a general speedup or a literature priority claim. Check the excursion length, treatment of exceptional steps and identity of the two scan streams. Next test whether a genuinely output-dependent table can force both a long materialized stream and a bound on work signals. Neither unrestricted PB ⇒ Many nor an independence conclusion follows.

**Arithmetic control.** Python 3 checks the large-distance comparison, without testing the pumping argument.

```python
n=0
for k in range(1,129):
    h=24+9*(2*k-1).bit_length()
    for r in range(h,2*h):
        d=h*r+1
        assert d*(d+2-2*(h-1))>(d+1-h)**2
        assert (d+2)*d+1==(d+1)**2
        n+=1
print(n)
```

Expected 11145.
