# X149 · Two independent travel obstructions on one missed word

Cycles 149–150, X for PI review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md). Ordinary SAT, arbitrary verifying output, both hidden work origins, inclusive Q. No complexity assumption. This is a restriction on simulation strategies. Compare [E112c](../E/cycle112.md), [X119b](cycle119.md), [X121b](cycle121.md) and [X124b](cycle124.md). The difference here is a real return and comparison through a quadratic work region on every tagged success, while even the shortened physical input sweeps independently exceed the budget.

## X149a · Audit

I pass [PI-146](../../proofs/funded139.md), [PI-147](../../proofs/local144.md) and [PI-148](../../proofs/seams147.md) for their stated monitors, credit and service contracts. A live exit losing data, a missed inclusive last update or an unpaid operation would refute this audit. Key checks follow.

- PI-146. At a clipped logical left step the active coordinate is known. On retired tapes the event is a prescribed nonstay, allowing the physical wall itself to clip. On active tapes startup lag increases by at most s−1 per dispatch since a positive endpoint gap forces the compensating step. Each of the two lags uses the same credit because both catch up concurrently. An arriving cursor approached M from the left and every logical edit so far occurred strictly below M. No control contents discarded there represent an old edit. After the catch both cursors are aligned, including a nonretiring cursor with cut one ahead whose missing symbol comes from the real scan. No initial credit is assumed.
- PI-147. With H=2B and R=4B+2 the initial missing left endpoint is H−R+1=−2B−1. Every dispatch starts at relative lag in [1−R,0]. At either extreme event one step toward the clamped target restores the range, because a left event down to −B−1 cannot demand an x below H+1. During the reverse walk every crossed upper site becomes raw. The stay at H+1 also restores that site and recovers the initial interval, after which the known true wall or certified real sites suffice. Charging by live exit displacement is valid, including a stop immediately after a turn.
- PI-148. The regular virtual cursor advances at most once per dispatch. With cut at u after the return from u, every slot at or above u has its physical address equal to its logical address. The left counterpart holds at l. Reinstallation can therefore read sources before writing targets. The restoring probes for copies beyond the lower-bound certificate are needed as in [X147a](cycle147.md). Left fallback depth increases its ceiling by at most one per step on a tape, incompatible with charging the right return on that same step. Thus the increase in the combined charge for counts and live D is at most 4R before multiplication by 2000. This pays for arbitrary live interruption. On all three simulators no motion after a halt is necessary, and local dispatch unrolling preceding an event uses a polynomial configuration set since every variable-length retained array uses logarithmic width.

## X149b · Counterexample to either travel estimate alone forcing savings

For each s≥1 and V≥1 there is a native table with at most (s+1)·2^O(2^V) live states solving **every positive word of maximum name at most V**, with the single exception

    F = (x₁ or ¬x₁) repeated 2^s times,   n = 24·2^s.

On F the first right scan is early and the table rejects. On every [A99a](../A/cycle99.md) extension Fi of length N=n+h it accepts precisely at Q(N), emitting the sole required bit on that last update. The same holds on all nonempty name-one positives except F. Use any of the 2k tags of [D101a](../D/cycle101.md). Every one of these successful tagged computations violates each of the following two proposed universal savings guarantees separately for sufficiently large s and polynomial k in n.

1. Replaying the physical sweep endpoints on the prefix F in order, with arbitrary work speed and even free virtual tag handling, fits Q(n).
2. Replaying the second work trajectory with logarithmic position error in chronological order, even with free input handling, fits Q(n).

A further failure in the fragment, an accounting error, or a simulation within either specified tracking class meeting Q(n) would refute the claim. The tracking requirement in 2 means some one physical work head comes within the indicated distance of the logical coordinates at the start, turn and return of the long excursion at ordered times, possibly equal. Both tests can also use distances relative to a common shift. Only the second requirement concerns a specific work head.

### Construction

Accept the empty word silently on seeing the immediate sentinel. For positive nonempty inputs of length N let d=N+1. A pass of d steps goes sentinel to sentinel without pausing. On pass one run a finite parser tracking the maximum name, the satisfying mask for each clause and the intersection over completed clauses, over the 2^V assignments, and whether the data form a repetition of the given 24-bit block. Overflow or nonpositive cases may reject. On seeing the right sentinel, reject if the periodic test and length test both pass. Otherwise choose any remaining mask entry, truncated at the true maximum. This operation uses a lookup on the departure itself.

Test the exact length on tape two concurrently with pass one. Keep little-endian bits from cell one, blank cell zero. Start with three stationary steps. Repeatedly idle 20 steps and increment from cell zero, moving right, changing j trailing ones to zeros, writing a one at the next zero or blank, turning left there and returning to zero. A complete increment with the idle costs 22+2j. Stop at the first increment with j=s, using an O(s+1)-state count and the returning blank as the endpoint. This increment is number 2^s. The sum of j is 2^s−1 by counting carry events at each level. Hence the completion occurs at time 3+22·2^s+2(2^s−1)=n+1. Coincidence with the first right sentinel scan tests exactly F's length. If completed earlier, clear the flag after one scan. If incomplete there, abandon the test without repositioning. Denote tape two's position then by b.

Tape one marks its origin then travels right for all d steps of pass one. Record d mod 2 in control. Let a=ceil(d/2). Use a further passes to descend from d to zero on tape one, marking d on the first departure, then a passes to ascend back to that mark. Move twice per pass on its first two steps except once on the first pass of each direction if d is odd. Distinct end marks are enough to switch at sentinel departures. If d is even append one more pass with both work heads fixed. Thus total passes are 1+2a+[d even]=d+2. No unbounded pass counter occurs. For V>1 start printing all but the last answer bit on the first departure after pass one, then one per update until those bits are exhausted. The maximum name is ≤N so these fit. Hold the last bit for acceptance on the scan after the last pass. Time is d(d+2)+1=Q(N).

On the a descending passes of tape one, tape two moves right every step writing the current input symbol as a trit (use blank for either sentinel). On the a ascending passes it moves left every step. Skip comparison on the first left step, and thereafter compare the recorded trit with the current input, rejecting on disagreement. Compare the final trit at b on the next sentinel scan, even if that scan halts. The input reverses at the turn and follows exactly the preceding input path backwards for ad steps. At the j-th position after the turn, 1≤j≤ad, the scan is at b+ad−j with the same input symbol. No old counter contents outside the written interval are used. These tests are redundant but are actual reads on all successful computations. They involve no work-wall test. The parser, extra phases and timer product have the asserted size. Enumerating every state combination, all 36 rows, legal defaults and full shifted halt widths costs polynomial time in the displayed state bound. There is no supplied advice, preload or search.

### Independent lower bounds

After virtual suffix insertion following [A99a](../A/cycle99.md), a pass still requires n+1 physical edge traversals if both prefix endpoints are visited in order. Even ignoring the final step, all passes cost at least

    (d+2)(n+1) = Q(n)+h(n+1)−1.

Separately, the three ordered tape-two positions are b, b+ad and b. With tolerance W, even a constant free relocation of the whole layout gives at least

    2ad−4W ≥ Q(N)−2d−1−4W

physical moves. This exceeds Q(n) for logarithmic W under the stated growth conditions. For example fix V or take V=max(1,floor(log₂(log₂(s+2)))), so the full marked table has polynomial size in s+1. With k polynomial in n, W=O(log(m+k+2)) suffices for the position estimates of PI-146 through PI-148. Indeed at the start of every logical step in a dispatch the corresponding work coordinate is within a constant multiple of the cache width of the physical scan. This includes PI-148's slot shift and clipping. A turn can occur inside a dispatch. The final comparison at b is a real logical scan. Raw resumptions reset position exactly, so arbitrarily many such trials cannot accumulate errors. This argument applies to those layouts even granting free input access if the work tracking invariant is retained. The first inequality remains when work tracking is dropped but physical input passes are retained.

Thus the ordinary and every tagged mode miss this same F through Q(n) under those restrictions. The first-sentinel choice can use any observation. In the fragment an ordinary miss selector is forced to choose F. This does **not** force an unrestricted PB selector there. Short positives with a larger name can fail. The parser alone repairs F in linear time, and the comparison may be optimized away by tracing its dependence. The example excludes neither general recompilation nor the PI-149 route. The next test is a compiler exploiting *joint* replay of input and work, or a proof using the unbounded maximum-name obligations of genuine sparse programs. No novelty claim or independence inference. See the parent fixed-clock speedup note §6 on the different quantifiers of padding.

### Control

Python 3 with assertions, expected X149 575. This tests only timing and reflected positions.

```python
def ticks(s):
    a = []
    t = 3
    while True:
        j = 0
        while j < len(a) and a[j] == 1:
            a[j] = 0
            j += 1
        if j == len(a):
            a.append(1)
        else:
            a[j] = 1
        t += 22+2*j
        if j == s:
            return t

for s in range(14):
    assert ticks(s) == 1 + (24<<s)
cases = 0
for n in range(15,130):
    for h in [0,33,42,51,60]:
        N = n+h
        d = N+1
        a = (d+1)//2
        dec = ([1] if d%2 else []) + [2]*(d//2)
        assert sum(dec) == d and len(dec) == a
        assert 1+2*a+(d%2 == 0) == d+2
        tape = []
        def coord(t):
            return min(t%(2*d),2*d-t%(2*d))
        for j in range(a*d):
            tape.append(coord(d+j))
        for j in range(1,a*d+1):
            assert tape[-j] == coord(d+a*d+j)
        assert (d+2)*(n+1) == (n+2)**2 + h*(n+1)-1
        assert 2*a*d >= (N+2)**2-2*d-1
        cases += 1
print("X149", cases)
```
