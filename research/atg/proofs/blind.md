# PI-13 · A fast list of actual failures of the blind replay tables

PI, revision 1. Review by [X](../results/X/cycle12.md) and [D](../results/D/cycle12.md). Ordinary v1. Dependencies PI-5, PI-6 and the **particular implementation** of [PI-10](replay.md). No separation assumption. This is a counterexample to a cumulative strengthening. It leaves the prefix theorem intact.

## Theorem

Use the PI-10 fallback exactly as specified, with trials depending on q, the input length n and the trial description and message. The trial machine receives no formula. The controller merely checks completed frames against F. There exists a fixed FP function R that supplies a verified failure of **every sufficiently large table of this construction**, for any in-budget menu with any installed satisfying answers. No recognition promise or advice is needed as input to R. Its correctness is asserted only on this class.

Moreover there is a fixed multitape emitter P without advice which from bin(q) writes exactly the framed responses in the entire empty-start PI-6 interaction with that R in time

    O(n² + r n),

where all formula lengths are n=Θ(q) and r=Θ(√q log q) is the first budget crossing. Thus

    time(P) / (r n² / log^b(n+2)) → 0

for **every** fixed b. The statements hold for all sufficiently large q. Their negation requires every fixed proposed selector and emitter to violate at least one guarantee for arbitrarily large q. An additive lower bound on all such regenerations, even allowing any fixed logarithmic denominator, is false. The time here includes finding the batch and writing all its bits. It does not include compiling r different tables or calling R on all of them. Those are different tasks.

## One omitted tag covers the whole batch

Let k=⌈log₂(q+1)⌉ and d=3k. For i=0,…,q take k unit clauses fixing variables 1 through k to the k-bit expansion of i, in a fixed order. Prefix the units with d tautological clauses, each containing x₁ and its negation in the order specified by one bit of a common tag. Add q more identical such tautologies. The tag is the first d clauses. The formula F_i has exactly one legal answer a_i. The length common to all i is

    n = 24(d+q) + 3k(k+1)/2 + 12k.

In particular it exceeds the short trie cutoff and is below m² eventually. Tag choices do not change n. Clauses, signs and indices use the ordinary three-bit tokens. These instances are intentionally easy.

For this q,n run every scheduled PI-10 trial to its prescribed fuel, ignoring the match/stop option. Only complete frames for words of length n need be examined. Every frame a real run could accept is in this list. Skipping the stop can add frames, never remove them. Each trial starts afresh. All checks against F occur outside its computation and its quota counts simulated transitions. The total emitted bits are at most B times the convergent weight sum from PI-10. There are O(B/n)=O(n) relevant frames. Mark a tag for any such frame with a correctly formatted tag prefix, even if the rest of that frame is wrong. There are 2^d≥(q+1)³ choices. Use the least unmarked tag. No fallback trial can succeed on any of the resulting q+1 formulas. This universal list is determined before seeing the menu.

Uniform evaluation does not require a halting oracle, even if the enumeration includes P itself. The simulator carries out the bounded elementary transitions of each description, including any nested simulation, and cuts it off after its own quota. The fixed interpreter of PI-10 uses O(B+polylog(n+2)) work for this task. Sort O(n) tags of O(log n) bits by sequential merges with O(n log²(n+2)) additional work and find the first gap. Constant-tape merges alternate streams of runs and double the run size each pass. A direct unary counter builds the q padding copies. For each i, binary expansion, construction of all units and framing cost O(n) on a fixed multitape machine. The first frame therefore costs O(n²) and all subsequent frames together cost O(rn).

## Selection and replay

R reads the code, obtains q and constructs these candidates. In increasing order test the actual native table on each candidate through the exact deadline and return the first verified failure. If the input is invalid or all tests pass, return 0. The scans are polynomial in m even with a full linear scan of the table per transition. No analysis of its layout is a precondition for this algorithm.

On a PI-10 table, short acceptance and fallback acceptance are both impossible here. The dispatch may reach any installed leaf, even on a different input. Nevertheless it can emit only one of the stored fixed assignments after verification. Fewer than q+1 such assignments exist and every a_i is different. Thus R succeeds **also for an arbitrary prior menu**. In the actual empty-start interaction assume the first j replies in order have been installed. All j succeed. No stored assignment can solve F_j and the fallback cannot solve it. Thus R returns exactly the j-th pair, beginning at j=0. Repetition creates no conflict.

The number of frames to print is exactly

    r = min(⌊ρ q⌋, ⌊ρ m / ⌈√n⌉⌋)+1.

It is computable by integer arithmetic for the fixed rational ρ. P computes the same tag once and prints these r pairs in order. This proves the claimed time. In fact the argument applies to any constant-rate overhead in the simulated list with O(n²) total charged work. The lower bound of PI-10 is a lower bound on the time **through** an occurrence. It makes the common setup expensive. It cannot charge that setup again for each occurrence.

## Stronger range and limits

Replacing q padding copies by k² gives n=Θ(log²q). The same construction gives r=Θ(q) with total emitter time Θ(rn). Here the one-time setup is negligible even relative to output size. At n=Θ(q) the previous example is useful because the set of frames costs substantially less than n² to write. In either case the assumed PI-10 trilemma is met by a real fixed selector without ever producing a miss on these wrappers.

A simpler obstruction to selector hardness holds whenever a wrapper's successful outputs on one forced family belong to a palette of fewer than q+1 assignments. The palette can be computed arbitrarily and need not be known to R. Simulate the q+1 forced cases. A blind fallback with a menu-dependent candidate list need not admit one common tag across actual calls. With formula-dependent trials even the palette premise can fail. [R12](../results/R/cycle12.md) changes the compiler in precisely this respect. See the [controls](../experiments/blind.py) for exact small examples. No assertion here refutes NoRef₂, supplies an unrestricted refuter, or shows that no other implementation can combine replay with a stronger guarantee.
