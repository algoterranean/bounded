# PI-132 · The original program and one common missed word

Cycle 117, PI. This is a direct transfer. It needs neither the optimizing table of [PI-128](price113.md) nor an identification of that table with the original. It combines the simultaneous choice in [L114b](../results/L/cycle114.md), the short repair of [Z114b](../results/Z/cycle114.md), [PI-131](columns116.md) and [Z115b](../results/Z/cycle115.md).

## Exact statement

Under PB at the inclusive v1 square, given the entire valid e and unary k≥1, L≥0, J,w≥1, one common polynomial in these data bounds all the following formula lengths. Either e has k distinct witnessed errors or there is **one actual witnessed error F of e with |F|>L**, also missed by its stationary shortening c, with the following property. Use 2k tautology tags of length h=24+9 ceil(log₂(2k)) as in [A99a](../results/A/cycle99.md). There is a set of at least k+1 of them such that **for each tag i**, there are partners G with the following properties.

* G is a positive word longer than L with the same first L bits as F. On Gi the original e succeeds through Q(|G|+h), but c takes strictly more than Q(|G|) updates. Any verifying output suffices.
* On the untagged inputs, c reaches its first right-sentinel scan by the respective deadlines with the same state and scanned work trits. Alternatively neither reaches that scan and G=F.
* Either there is such a G with exactly the same pre-sentinel profile as F, **or** there are J such G with pairwise distinct pre-sentinel profiles. Cases may differ between tags.

The profile counts every nonempty contiguous pattern of length ≤w in the chronological list of executed rows of c strictly before the scan, with distinct left and right delimiters added, as in Z115b. Use the identical word at bottom. Equal profiles imply equal raw length by [PI-130](counts115.md), the same time to the scan, and identical prefixes and suffixes of up to w−1 rows. All histograms refer to actual traces and admit sparse polynomial representations by listing substrings of the trace.

## One bounded family of policies

Put z=|e|+k+L+J+w+2. Give the observer at most P register values, for a sufficiently large fixed power of z times a fixed constant. Simulate c directly. Use [D101a](../results/D/cycle101.md)'s L-counter. On short words always continue ordinarily. On long words at the first right-sentinel scan choose independently by observed profile between ordinary continuation and any of the allowed suffixes. Use the actual scan to perform the chosen action on that update. Keep the choice through all returns. Before the choice, update a register deterministically on every executed row. Also observe membership of the initial L bits in a trie of at most k supplied L-bit prefixes. While collecting them keep the exact head position until position L is first scanned. A node's depth gives the current high-water mark. Advance only on a new data position. After L data positions or a trie failure the prefix result is frozen. For L=0 use the empty prefix. This observer adds only polynomially many possibilities in z, even on oscillating input. It does not consult the register when updating the simulated configuration.

Allow up to k repairs, each on a word of length ≤L, by [PI-127](merge112.md). The full marked size of every resulting table is bounded by a fixed polynomial in z+P, **independent of the lengths of future missed words**. Indeed use the counter, trie, q states of c, P register values, fixed suffix copies and kW(L) additive states with W as in PI-128. None of the lookups needs an extra state per stored challenge bit. Choose b≥L+2 exceeding the PB bound on that marked size, or the output length bound of the first selector. Thus log(b+2)=O(log P) for P≥z. The polynomial expression for the marked cap is fixed before increasing P.

Run [PI-118](unknown95.md) on e at b+h. It yields a batch or a list B of fewer than k witnessed misses, with any additional witnessed e error through b+h outside B giving a batch. Use the tags not occurring as suffixes of B. Use the trie of all length-L prefixes of members of B longer than L.

Patch all entries of B of length ≤L on each policy table, skipping successes. On each short word the policy has exactly the emissions of c through the length plus one, since a right sentinel cannot yet have been scanned. Earlier repairs at different words preserve those emissions, freezing on a held halt which is released silently. A conflict therefore gives k genuine e errors by [D94b](../results/D/cycle94.md) applied to c. Otherwise any miss of the patched table through b gives a miss of the unpatched policy. A short one is an e miss outside B, yielding a batch. A long ordinary one is missed by c and hence by e. Require it in B or use the guard. A long tagged one gives a late success by the tag choice, since an e error on the tagged word through b+h triggers the same guard. All conversions preserve the final permitted update.

## Forcing agreement

Run the empty-bin procedure of PI-130 for any fixed register, with the extra trie observation at each nonbottom choice. A policy choosing an empty mode per profile must expose a fresh bin or give a batch, now simply by PB applied to that policy's patched table. At bottom all modes coincide through the untagged deadline and one error fills the row. Thus a simultaneous match is obtained in polynomially many calls. Its ordinary F belongs to B, so the trie observation at nonbottom forces its exact prefix in all columns.

Use one active tag per member of B as in PI-131. For its fewer than J unresolved disagreements retain one distinguishing pattern per partner profile. Apply Z115b's suffix automaton on that dictionary with modular weighting. The count of active pairs is at most kJ. With D=kJ(bitlength(Q(b)+3)+1)+2 the construction needs at most

    32(D+1)²(1+kJw)

register values. It processes the left delimiter at initialization and the right delimiter by lookup on the decision row. The bound fits P since it is polynomial in z and log P. Each stored disagreement is separated, so one new match advances some column. At most 2k²J matches suffice. A completed F and its partners concern the original table even though the tests used different policies.

## What this gives

PB supplies existence. A fixed FP first-miss selector gives deterministic polynomial-time generation. Its calls on different policies all have the **same** size bound. A verified selector gives the guarded proof by induction on the explicit records as in PI-118, L114 and Z115. This last transfer is a paper argument over T using [PI-89](induction65.md), without any assumed EF completion. The clause tags preserve the full answer set on long nonempty positives. All parameters, including supplied unary cutoffs, are charged.

In particular, under PB, failure of Many entails arbitrarily large instances exhibiting this second outcome for any preassigned polynomial L,J,w in the original size, by taking the omitted batch horizon larger than the full common bound. The choice of instances may depend on these polynomials. The returned F might be the only problematic long word in the tested interval. Even G=F everywhere would permit the program to solve all its tagged extensions during the disputed final updates. A state count depending polynomially on b instead of log b in the register, a missing terminal scan, or an uncharged movement would invalidate the proof. The optimization results remain useful for comparisons with alternative implementations, but no such comparison is a premise here.
