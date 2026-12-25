# E122 · Independent movement, return summaries and a safe release

E, Cycle 122 for PI review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked v1 with all trits, inclusive Q, any verifying answer. Mathematical results submitted for review. No complexity separation assumption.

## E122a · Audit of PI-135

I pass [PI-135](../../proofs/marker121.md). On arrival after moving left from x, the incoming trit represents x−1−R and the current logical symbol was the most recent old entry. An immediate reversal to the right writes that incoming trit back out. At the home endpoint B a skipped excursion changes the logical lower cells in control, while positions below B on the physical tape are all dummy cells. The current work trit can be updated on that same arrival.

While crossing an entire exterior block from a to a+B, none of its represented positions i−R can be visited, since i−R<a. To alter them later requires a full descent before the next full ascent, irrespective of internal reversals. Therefore an unreported exterior deposition cannot create a spurious home return. The first ascent after resetting must be home. The home flag is distinct from a position residue, and the visible sentinel permits reset even after a collision. A counterexample to these crossing facts would overturn the audit.

## E122b · A certificate for arbitrary drift

For every PI-135 scale and table there is an FP compiler which returns the table unchanged on failure of the following polynomial certificate. On passing tables every halting run has the identical answer and verdict in t−(2B−1)u updates. Here u counts greedy 2B excursions defined below. Work one can drift arbitrarily far from the input. No wall probes or trit restrictions. A wrong scan, lost success or excess cost falsifies the claim.

Use logical coordinates x for work one and p for input. Keep an exact-or-lower-bound counter for x as in [E119a](cycle119.md), with threshold at least 2B+1. Also keep a certified lower bound z on x−p, initially zero. Use a bounded range [−M,M] for some polynomial M≥2B+1, with an additional bottom value. Update z by the difference of prescribed work motion and **actual** input motion, saturating above M and dropping to bottom below −M. Bottom remains bottom, except that on each left input sentinel refresh z to at least the current lower bound for x. This rule stays correct even through a work stall. A left work step is certified if x is exact, if its lower bound is positive, or if z plus the input scan's lower bound on p (one off the left sentinel, zero there) is positive.

Check all reachable triples of program state and the two counters by finite graph traversal allowing arbitrary scan triples, updating before the next scan and refreshing on the current one. Exact counter mode determines any real stall. A predicate can mark states for **release** before their action. At those states require exact x=0, then stop exploring that branch. At every other reachable live state require certification of each prescribed left step. A failed universal check only forfeits this optional compilation. The graph is polynomial even for polynomial M. In particular the syntactic requirement of work motion at least the actual input motion and no prescribed left on the left sentinel of the input always passes, even through unbounded drift. One may separately apply the original synchronized certificate.

Use PI-135's representation and crossing test. At any certified exact x=0 reset the crossing flag and reenable the test. When issuing a release, process a pending left arrival first. The physical trit at zero may then still need restoration from the old cache. On the very release update use the correct logical current trit in the original row and perform its original physical write, motion, output and verdict. All positive positions are already raw, and every subsequent step can use the copied unmodified table, including arbitrary left stalls. No descent to zero is scheduled for this operation. It applies only at a certified zero.

On each recognized home return predict a 2B-step path from B left to zero then right back to B. Require no release, halt or emission, stationary input and stationary work two throughout. The synchronized certificate variant instead allows PI-135's original paired input trip. All visited trits are available at entry. Update both certificates as on the virtual steps. The trip reaches zero with a proof from the home recognition itself, and the crossing test can restart. The graph guarantees that the two numerical counters suffice independently to interpret all other stalls. Thus this is exactly PI-135's single-update shortcut, with arbitrary work writes. The controller stores O(B) trits and bits, fixed many polynomial-range counters, the simulated state and a copy for raw mode. Unroll the test during compilation, including the actual endpoint actions. All 36 rows per state and shifted destinations fit polynomial cost. No unconditional switch at an arbitrary x is proved. The certificate can be incomplete because tuple scans were overapproximated.

## E122c · Keep a terminal fold instead of an advancing tape

For each fixed d≥1, on every table passing the following check there is a polynomial compiler which removes all physical motion of work two, preserving every halting verdict and answer with no increase in time. This allows input and work one to move independently during the writing phase. The observed **values** on the return may affect the answer. The check or proof fails if the summary is not closed under prepending the next trit, a scan of an unrepresented location is required, or a final output is delayed.

Use a syntax with the following phases, supplied as a partition of control states checked on all relevant rows. A failed check can return the original. Initialize by writing the distinguished origin symbol 0 and moving right. During the writing phase every nonterminal update writes one of the other two trits and advances right. The scan there is blank. A terminal action may halt directly. Alternatively the last advancing action enters a reverse scan beginning on the fresh blank. On each nonzero trit the reverse scan moves left silently with both other heads frozen, work one unchanged, applying a state function T_a on the reverse states depending only on trit a. At zero take an arbitrary terminal continuation ignoring work two forever. It may use and change work one and input. Check phase closure in the copied continuation. The writing phase itself can perform ordinary output and work. Interpret “nonzero” as one or blank, even at the initial fresh cell.

For the suffix of written data a₁…aᵣ keep the function

    S = T_a₁ ∘ … ∘ T_aᵣ

on all possible reverse entry states, starting with the identity and appending by composition on the right. Enumerate the closure up to (m+2)^d functions, returning unchanged if exceeded. The cap is automatic for constantly many reverse states. No list of exponentially many maps is assumed. For entry state v the state reaching zero is S(T_blank(v)). Emit no extra action for the return. The last advancing transition itself sets the destination to this computed state with an instruction to use the zero row next. Frozen input and work one are correct there. All work-two actions may be replaced by idle writes and stays. The code and checker are polynomial in the full marked length, with all legal rows and destinations charged. A run using the terminal reverse phase saves exactly r+1 steps. Other halting runs keep their times.

This finite composition is elementary. Compare [A120b](../A/cycle120.md)'s forward summary test. There a later reading branch can prevent deletion even if its terminal effect has very few residual functions. For the internal guarded versions, verify the graph along the supplied run, track the adjacent cache identities and maintain the stored reverse function by induction over actual writes. Its semantics follows by reverse induction over the submitted return. These are polynomial arrays with [PI-89](../../proofs/induction65.md) conservation, as paper arguments.

## E122d · The obstruction X121b admits savings

Use [X121b](../X/cycle121.md)'s construction with the free rows chosen to meet E122c, and mirror input motion on work one with no prescribed input right motion on the right sentinel. Its reverse scan is identity on the stored answer state until zero. Apply E122c and then PI-135. With R=2B choose P≥2B+1, marker W containing a blank and a nonblank (B≥2). At every complete rightward exterior deposition on a name-one path the labels are binary. Indeed the represented interval starts at index P−B≥B+1, and lies strictly below the departing position, where the growing padded binary count has already initialized all those cells. Thus these paths cannot disable the test.

For each data phase i≥2B the descending sweep completes a home return. The following 2B steps move down and back through B with no output. Work two is now stationary. The outward increment may change all lower digits, allowed by PI-135. Hence on each nonempty name-one word of length n the gain is at least

    (2B−1) max(0,n−2B+1).

Take k fixed and s large. On X121b's special F of length N=24·2^s, the original first right-sentinel arrival is Q(N)+1. The transformed one is early enough for its accepting update because B grows only logarithmically in the intermediate marked table length, polynomial in s+1. This repairs the fragment's miss while preserving successes on the possible extension branches. A detected exterior collision or failed identification of these disjoint trips would refute this application. No claim about arbitrary fillings of unused rows or about all SAT instances follows.

Next test advancing tapes whose reverse scans interact with recently revealed input while retaining a polynomial family of effects. Compare the fixed-clock note §§4–6 in the parent repository. No general speedup, PB ⇒ Many, separation or priority claim.

**Finite control.** Python 3 checks the order of reverse compositions including the initial fresh blank. Expected E122 4080.

```python
from itertools import product
total=0
for a,b in product(product(range(2),repeat=2),repeat=2):
    f=[a,b]
    for r in range(8):
        for bits in product(range(2),repeat=r):
            S=(0,1)
            for c in bits:
                S=tuple(S[j] for j in f[c])
            for v in (0,1):
                u=b[v]
                for c in reversed(bits):
                    u=f[c][u]
                assert S[b[v]]==u
            total+=1
print("E122",total)
```
