# Z170 · Polynomial retreats from a certified context

Cycle 170. Z for independent review by PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), ordinary marked [v1](cycle32.md), inclusive Q(n)=(n+2)², arbitrary verifying output. Paper arguments. No separation premise or priority assertion.

## Z170a · Independent review of [E166](../E/cycle166.md)

I pass both claims. On renewal the initial lead a is between zero and D−1. If the outward target is attained after D−a steps, H steps without meeting leave the physical head no farther right than p₀+2D−a−H. Turning earlier improves the bound. If the gap is one on return with a logical right step, the physical stay gives equality, terminating the plan. Left clipping of the **physical** return would already imply equality. In contrast a logical clip can only reduce the measured retreat. At a payment the last launch is followed by H uninterrupted logical steps. A new launch at the payment boundary sees the unpaid logical scan unchanged after recovery.

A first visit to each anchor has a valid left cache. The anchor fires unless an existing plan already covers the target, the wall was reached or C releases were used. A new goal during this last approach cannot decrease the physical position at which to turn. Early halt before scanning the logical wall supplies the extension batch, including acceptance on a move to that wall. At most |B|<k paid intervals have exact anchor pairs. Each modular refinement need only separate already encountered unequal pairs against the anchors. A lost success paid more steps than its slack, even at last-bit acceptance. An earlier unrecorded release, repeated retained pair or guard failure would invalidate this audit.

## Z170b · Independent review of [X168c,d](../X/cycle168.md)

I pass. At a retained two-bit token prefix, 01 can be completed with the desired sign. At 00 the actual delimiter suffices with a true literal and close if needed. At 10 a terminating stroke can require precisely one additional terminator before that same repair. The worst cost is 16 bits. The recurrence counts each complete true clause by subtracting the all-false sign choices from all choices on each name sequence. For the normalized recurrence, at degrees t≥10 every positive summand with i≤t−5 uses an earlier degree at least five. Their mass is at least the positive first mass, and one minus this partial mass decreases exponentially. Multiplying the partial masses maintains a positive lower bound, confirming the leading coefficient.

At the distance-18 cut, finishing the already started positive literal plus the final close uses 3i+6 bits, so at most 15 remaining bits permit only i≤3 and no second literal. The chosen earlier units exclude all three. In the larger example the delay permits every matching positive of length N≥n except the designated failure to finish since Q(N)−Q(n−3)≥6N+3. All shorter appendices see only fixed names, and counting the designated miss still gives fewer than k. Changing the cap after measuring that exponential trie would invalidate a PB comparison. A cheaper positive completion at 18, a missing family in the count or a trie timing overrun would refute the audit.

## Z170c · Replace both logarithmic storage limits in E166b

**Conditional theorem under PB.** Keep all the alternatives of E166b, quantifiers, first-scan guarantees and genuine slack bounds, allowing arbitrary unary D≥45+9 ceil(log₂ k) and H≥4D. Use C=k+J and N=2DC+2D+H. Count both new parameters in the one polynomial horizon. Each charged interval is now H steps long, travels left by **more than H−2D**, and begins with precisely the H data bits immediately to the left of some matching anchor. Every earlier paid interval on B satisfies this as well. Failure of all alternatives, loss of a promised launch, an unavailable scan or a state count exponential in D or H would refute the result. A large H is meaningful even at the old logarithmic D.

**A certified suffix under reversals.** Build a prefix trie including the H-bit left strings from the long B anchors at p=n−D+1. Their distance from the left wall exceeds H. The logical observer keeps a node z certifying an actual suffix of the data strictly left of its head, initially empty. On each right move append the departed data bit and take the longest suffix of this augmented string lying in the trie. On leaving the left wall keep the root. On a left move truncate the final symbol of z if present. At stays and clips do nothing. The suffix assertion is preserved. The right operation uses precompiled transitions as in [Aho and Corasick, Lemma 3 and §6](https://www.cin.ufpe.br/~paguso/courses/if767/bib/Aho_1975.pdf#page=5). On a left move the longest suffix may be lost.

At the first arrival to p on the anchor word, z is exactly its H-bit left context. Indeed take the last visit to p−H before that arrival. The raw substring from p−H up to but excluding the current head is a trie prefix and a suffix of z throughout that approach. It starts empty. On a right move it extends to another trie prefix and the longest retained suffix ends with it. On a left move both strings truncate together. This proves exactness at p, without a bound on reversals.

**A tentative outward path.** For each anchor store also its D data symbols beginning at p. In addition to E166b's modular and observation match require z to equal the anchor's left context. Require that the already known data from the logical head through the current physical scan match the corresponding prefix of its D-symbol record. Launch only before the physical wall, with lead below D, respecting E166a's renewal rule. The following dictionary resolves ties and later renewals. On the next and subsequent physical scans, a first unexpected symbol before the goal causes immediate return instead of continuing outward, unless a valid new plan takes priority. A physical wall disables launches and turns back, as before. Equality on a turn ends the plan and allows ordinary service on the same update.

To implement this, keep the selected record number, current relative positions, phase and age. The position of any required logical scan before payment is at least p₀−H at latest launch p₀. The physical head is at most p₀+D and never trails the logical one. Every needed symbol strictly left of the physical head is in the certified left context or the confirmed part of the right record. A new mismatch at x is available on that very scan. Upon turning left it stays outside the required gap until a later physical visit. On a renewal rebuild the known gap from these same records and the current scan by table lookup. Thus no unverified prediction is ever fed to e. Payments use no logical actions. All H-step estimates remain valid because an earlier turn only shortens the outward leg.

On the true first arrival at a listed anchor p all earlier launches had strictly smaller position and hence strictly smaller target. If the wall has not been visited and payments are still available, the known prefix of the right record matches and the launch fires. No earlier plan can prevent this even if its next predicted symbol was wrong.

**Protection across renewals.** Use a shared right trie containing **every nonempty suffix** of every D-bit right record, with all their prefixes. The current node during outward service spells the confirmed string from the latest launch position through the data read so far. Turn on the first unavailable edge or on reaching the nominal target. Keep the last consistent node on return. On renewal start the new node using the actual known segment, still requiring the specific matching anchor's full right record to extend this segment. After the true listed launch and before the wall, the unread part can never be lost. If renewed from a larger position p′ while outward, the data from p′ to the true wall are a suffix of the original listed D-bit string. They lie in the shared trie irrespective of which later anchor caused renewal. Thus the next true symbol always has an edge while still before the wall, and the nominal target never decreases. Even a terminal node with no children authorizes motion onto the next position, where the wall can be read. The right trie has ≤1+kD² nodes. This addition avoids assuming that tied anchors predict identical unseen symbols.

The retained interval proof and pair separation of E166 now apply directly. For the frontier with larger D, [R163a](../R/cycle163.md) bounds the arrival at the *later* coordinate n−45−9 ceil(log₂ k)+1. Earlier arrival is no later. There is no token alignment requirement on the earlier coordinate. The physical first scan bound t+D+2DC still leaves room for all n output bits. Short listed words are handled as in E166b. State costs are fixed products of the logical control, two left nodes (current and frozen), one right node, linear-range positions and counters, observers and modular registers. All lookup arrays, the 36 scan rows, shifted halts, width certificates and marker have polynomial size before choosing b, with only logarithmic dependence on b. Preparation also pays for the full list and original runs. Compare [Z115b](cycle115.md)'s forward row dictionary and [D94a](../D/cycle94.md)'s prefix simulation. Neither gives a correct unbounded suffix after arbitrary backtracking. The launch certificate relies on **first arrival** for completeness, and on actual suffix inclusion for soundness.

## Z170d · Guarded generation

For each fixed polynomial horizon choice as above, the probe test with unary b is an FP computation giving a batch, explicit retreat data, or a table with the following universal guard. Given **any** lost old success through b, return k witnessed errors through the fixed enlarged horizon. A failing stated bound or a violation with no batch conversion refutes the claim. The table need only pass the specified B scan checks. It is unsafe to interpret an empty SAT search as an unconditional proof of preservation.

Indeed the polynomial guessing predicate checks a successful e computation and an unsuccessful simulation through the same cutoff on the guessed word. Apply [PI-118](../../proofs/unknown95.md)'s k labelled copies via [PI-89](../../proofs/induction65.md). A later violation fills every failed copy. Positive answers produce the actual records on which the next prime choice depends. Only the smaller retained pairs are fed to the next trial. The old queries never become recursive portions of their successors. For T=PV₁, take observers with T-verified transition definitions. Check the open record invariants by length induction in S¹₂(PV) on explicit arrays of lookup strings, every logical and physical transition, first arrivals, releases, the J prime refinements and the final guarded conversion. For the first-arrival suffix check use the last approach, found by a bounded scan of the supplied trace. For small primes use the factorial and exact-division verification in Z115b. Every bounded scan here returns a term, including a first failed check if any. Universal open conservation as in PI-89 gives the guarded implications in T. This is a paper argument. The parent repository's tensor plan §84 treats a different conservation hypothesis about successful traces, unnecessary here.

Ordinary PB covers the chosen table size existentially. An FP first selector can supply the downstream challenge when needed. Its correctness is usable inside T only with the corresponding proof. No extraction of a negative SAT fact, unguarded verified selector or independence result is asserted. The polynomial H may still be far shorter than b. A genuine uninterrupted left sweep can defeat this probe. Next try recovering the debt *during* the known H-step path.

**Control.** Python 3 checks the left certificate on short walks with repeated reversals. Expected Z170 96768.

```python
from itertools import product, combinations
count=0
for h in range(1,4):
  words=[''.join(t) for t in product('01',repeat=h)]
  for keys in combinations(words,2):
    trie={s[:i] for s in keys for i in range(h+1)}
    for bits in product('01',repeat=5):
      data=''.join(bits)
      records={(0,0,'')}
      for _ in range(12):
        nxt=set()
        for p,b,z in records:
          assert data[:p].endswith(z)
          if p==b and p>=h and data[p-h:p] in keys:
            assert z==data[p-h:p]
          if p>0: nxt.add((p-1,b,z[:-1]))
          if p<5:
            u=max((a for a in trie if (z+data[p]).endswith(a)),key=len)
            nxt.add((p+1,max(b,p+1),u))
          count+=1
        records=nxt
print('Z170',count)
```
