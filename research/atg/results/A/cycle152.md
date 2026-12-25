# A152 · Change which head reads the input

Cycles 152–153. A for PI and E review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), ordinary SAT and any satisfying answer by the inclusive quadratic deadline. Paper arguments without hardness or priority claims.

## A152a · Audit and the virtual suffix correction

I pass [E149a,b](../E/cycle149.md) for a physical input of length N and [X149a,b](../X/cycle149.md) for fixed V or the stated slowly growing example. The following distinction matters in [D101a](../D/cycle101.md).

The periodic source has d+3 logical sentinel scans separated by d. An interval of C physical actions gives at most LC annotations. Between exceptional actions, equality of state and input residue forces the same marked output on earlier and later visits up to the first physical boundary. Hence the last H consecutive interior steps cannot end in a mark. In a return to the same sentinel the first repeated state and residue gives a displacement cycle. Nonnegative displacement away from the departing sentinel cannot yield the required return without another boundary. Negative displacement forces a return within the stated quadratic J. If both anchors of a consecutive retained pair were on the same boundary without intervening traversal, either the elapsed separation would be too short or among the last S+1 visits two would agree in state. The path from the second through the latter mark then copies to the first within SJ+H+1, again impossible. Deleting an exception and its H followers removes at most one mark, leaving at least d+2−2a disjoint traversals as claimed, with the bound vacuous if negative.

For the actual shorter input U repeated r−1 times, simulated input U repeated r times, the periodic proof still works but each required traversal costs d−h. This gives

    T ≥ (d−h)(d+2−2a),    T−Q(N−h) ≥ (d−h)(h−2a)−1.

Thus a≥ceil(h/2) is necessary under that version when d>LC+(h−1)² and d>h+1. The stronger a≥h obtained at equal physical length need not follow from this calculation. Here we require annotation of the longer logical scan stream. Hidden side storage can generate actual prediction errors.

In X149b the increment phase takes 22+2j steps by traversing cells zero through j+1 and back with 20 idle steps. The exact-length flag is read at time n+1 before departure. The parity correction gives d+2 passes, and the reverse comparison of the last recorded symbol at b is done even on the possible halting scan. Twice the distance ad less four endpoint tolerances is necessary for any common physical cursor in the specified tracking class, since both legs cost at least ad−2W. The independent sweep estimate uses d+2 copies of n+1 even with the suffix free. The inference about W=O(log(m+k+2)) presupposes W=o(nh), as for fixed V and polynomial k, and does not quantify uniformly over arbitrarily fast growing V. These restricted results would fail with a missed traversal, faulty timer or annotation not determined by the declared finite state and scans.

## A152b · Online exchange with no setup cost

For each marked e, designate work A and call the other tape Z. Supply a polynomial size finite controller for predicting **A's scanned trit** from state, current logical input symbol, current Z scan and the physical read-only scan. It can update from these data and row actions. On the successful traces in question require the following.

1. Until first scanning the logical right sentinel the physical input follows the logical input. At that first scan the logical A head is also at the rightmost input coordinate d=N+1. From that scan onward A stays in [0,d], and the physical input follows A. The controller predicts every A scan correctly in these two phases. No agreement of head positions is required before the meeting.
2. Each aligned 240-trit Z block at every step, together with its zero-block flag, belongs to a fixed injectively coded family of at most 3^200 records, including both empty cases. Encode ordinary blank as 200 blanks. A useful family below works for arbitrary SAT grammar.

There is an FP native compiler preserving verdict and answer on all such halting traces. In the suffix starting at the first right scan, split the trace into maximal runs of nonhalting, silent rows prescribing stay on A. If these have lengths l_i, its time is

    t − 4 Σ_i floor(l_i / 24).

No right scan means no discounts. If claims are only on positive successes, behavior otherwise is unrestricted. There is no assumption about the number of input sweeps, relative positions of Z and input, Z direction changes, or dependence on these scans in the controller. Contrast [E109b](../E/cycle109.md) and [A110b](cycle110.md) requiring proximity to the logical input for their two work layouts. Here the read-only head itself performs a moving work service. Compared with [PI-136](../../proofs/packed122.md), we do not require home excursions or synchronized input movement after the switch.

**Storage.** One physical work tape represents logical Z and the other represents the logical input, independently. On the latter tape a block is a prefix of known symbols padded by unknowns. During loading this is exact because every newly reached input coordinate has had all positions to its left scanned already. With a flag and possible left and right sentinels the number of records is at most 2·241³·2^240<3^200. All unknown ordinary blocks use blank. Other records use arbitrary fixed injections. Each initial origin block flag is set in control.

For either logical head at v use encoded coordinate x=floor(5v/6) and offset v mod 240. Maintain the [PI-125](../../proofs/unit110.md) cut with cache [a−R,a+R), R=600, a=x or x+1. Physical positions i<a hold encoded i−R, positions i≥a hold encoded i+R. Negative encoded slots are dummies. The initial cut at zero already has blank exterior trits. The origin flag and offset implement clipping on Z. During loading read the physical input literally and install the scanned symbol each step. The first right scan installs its own sentinel too. Once installed, all logical input reads come from the stored copy, including this same sentinel, with both boundary tests explicit. This also works on empty input.

**Dispatch.** Before the switch simulate one logical update per physical action. Afterwards unroll exactly 24 rows if all are eligible in the definition of l_i. Otherwise take one row only, on its very scan, updating A by physical input movement and preserving any simultaneous emission and halt. During a candidate group the predictor sees a fixed physical scan since A stays. Ignore hypothetical changes if taking just one row. A simulated A step at zero may be clipped by the actual physical wall. An outward right move at d is excluded by the promise. Take arbitrary legal defaults on failed codes.

The two encoded heads move at most 20 slots during a group, one during a singleton. Every read and write, including the final logical write and any change of a whole codeword, lies within 221 slots of each starting cursor. These sites are internal to every intermediate cache. Carry out each net encoded displacement monotonically in parallel with idle padding to 20 updates or one. At position x the actual scan completes the closed window [x−R,x+R]. On a right move deposit encoded x−R and set cut x+1, on a left move or stay deposit encoded x+R and set cut x. Discard the deposited value from the cache. The next physical scan adds the missing outer trit. Remote exchanges never disturb the inner changes. No origin probes, prepass, return or terminal flush are charged because none is performed. All predictor and cache states, 36 scan rows per state, widths and halt numbers cost polynomial time and marked length in the supplied controls, with very large fixed constants. A stale logical scan, illegal movement or unpaid physical step refutes the compiler.

**Both counterexamples.** In E149, A is the first work counter. During loading all its scans are blank. Afterwards its origin trit is recognized exactly by the read-only left sentinel. In X149, A is again the first counter and the right mark is absent on the meeting scan, present on later sweeps after installation. Left and right marks may be distinct. No hidden origin sensor is used. A nonempty first sweep is followed by O(d) nonsilent, halting or A-moving steps over a quadratic suffix. In both examples the grouping therefore saves at least Q(N)/6−O(N+1) updates. The remaining work on E149 is blank. For X149 preserve all trits during comparison. Each Z block began as a binary prefix followed by blanks, allowing position zero to be blank. A subsequent overwrite replaces an interval of it by binary data except blanks forming an arithmetic progression on the overwritten interval (the sentinel times). Thus for each block the blank mask is specified by the background endpoint, interval endpoints, and first two exceptional positions or missing indicators (the interval end determines all later exceptions). Including the flag, there are at most 4·241^5·2^240<3^200 records. This handles stops partway through a carry and departures from an unfinished timer. The reflected comparison is still executed, with its exact input and Z scans. Finite annotations of at most 24 logical scans per action are available. For every fixed finite predictor on E149 and fixed U, as r grows, the native implementation consequently makes at least d/12−O(1) prediction errors on the two work scans together. Indeed d(d+2−2a)≤5(d+1)²/6+O(d) by E149a and the achieved saving. The same conclusion follows with the shorter physical periodic input and fixed h by A152a. The logical work stream had only one change. This distinguishes actual signals of the packed computation from signals in the logical data. It uses a new physical position for each service and escapes the X149 tracking assumptions. The gains exceed 2h(n+2)+h² for sufficiently large n with h=o(n), in particular on the original X family for polynomial k.

With D101a, if all relevant long tagged successes satisfy the promises and the displayed discount plus slack covers the gap, then PB gives a batch in one horizon by [PI-132](../../proofs/original117.md). For this transfer require success preservation also on short inputs, or simulate e directly on short inputs with a separate valid synchronized switch. Here one can simply impose the promises on all successes. No result forces any of these promises on selected formulas. There is no claim about provability or an unrestricted implication. Next test a partial exchange that restores an unpredictable A on failure without losing the final update.

**Finite control.** Python 3 checks the two arithmetic estimates and step sizes, not the whole compiler. Expected True and 186258.

```python
L=240
print(4*(L+1)**5*2**L<3**200)
c=0
for d in range(16,1500):
 for h in [33,42,51,60,69]:
  for a in range((h+1)//2):
   if d>h+1:
    assert (d-h)*(d+2-2*a)>(d-h+1)**2
    c+=1
 for x in range(35):
  for y in range(-24,25):
   assert abs((5*x)//6-5*max(0,x+y)//6)<=20
print(c)
```
