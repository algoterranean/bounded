# E46 · Near-linear histogram and fixed linear total circuits at bounded width

E with PI, Cycle 46, revision 1. Proposed for independent audit. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [E44](cycle44.md), [PI-53](../../proofs/robust44.md), [PI-54](../../proofs/total44.md), [L44](../L/cycle44.md). No separation assumption. We use the circuit variant and make no native transfer.

## E46a · A nonuniform histogram lemma

For each fixed ε>0 and H≥2, H labels from an alphabet of size H with vacancies allowed yield all H presence bits by O_ε(H^(1+ε)) gates of fan-in two and depth O_ε(log H). Every intermediate wire simultaneously admits polynomial-size nonuniform AC⁰ synthesis. A counterexample would rule out these three bounds jointly at some fixed ε.

**Compaction without ranking.** Fix ρ>0 and put D=ceil(H^ρ). Given N≤H^C slots of b bits with at most m marked, use a fixed bipartite multigraph with D independent ordered edges per slot to m D² destinations. There is a choice such that on every set of 1≤t≤m marked slots fewer than t/√D slots lack an isolated edge. An edge is isolated if its destination receives only one edge from the marked set counting multiplicity. If u≥t/√D slots lack one, at least uD/2 repeated destinations occur in the exposure sequence because every cell receiving a≥2 edges has a−1≥a/2 repeats. At any exposure the chance of a repeat is at most tD/(m D²)≤1/D. A union over the positions of ceil(t√D/2) repeats gives failure at most

    binom(tD,ceil(t√D/2)) D^(−ceil(t√D/2)) ≤ (2e/√D)^(t√D/2).

This beats N^t possible sets summably for large H. Fix such a graph nonuniformly, treating bounded exceptions directly.

Send each marked slot along its first isolated edge, then repeat on unsent slots using fresh destination positions for a fixed R>2C/ρ rounds. The remaining count is <1 under the promise. Even off promise forwarded items are distinct and failure is detected by any unsent marked item. Keep switch choices for reverse messages. This gives RmD² output slots. Isolation tests OR over other edges at the same destination. All exclusions together cost linear in incidence count by prefix and suffix OR trees with shallow interval tests. First-neighbor selection works the same way. Route b-bit payloads by ANDs and ORs with reverse messages of b' bits on the chosen edges. Total cost O_ρ((ND+mD²)(1+b+b')) for fixed C, depth O_ρ(log H), with shallow synthesis even on failure. Fixed graph choices are wiring.

**Recursing on digits.** Pad H to a power of two and split its address bits into p nearly equal digits with p a large constant. Each digit has radix ≤B=2H^(1/p). At a node with q slots and h remaining letters maintain q≥h. Let b now denote the actual next radix. For each digit separately try compaction of matching items for capacities m=h/b, 2h/b, ... through the first ≥q. Select the smallest successful capacity. With t matching items that capacity is at most max(h/b,2t), so all selected capacities sum to ≤3q.

For each capacity m compact the **digits** choosing m to O_ρ(ceil(3q/m) D²) positions. Each digit carries its entire first compacted buffer of RmD² items. Vacant positions carry all-vacant buffers. Recurse on each resulting buffer with smaller alphabet h/b, maintaining the invariant. Return each child's presence vector to its digit on the second compaction's reverse switches. Select the correct capacity at that digit, giving the corresponding contiguous output interval. At h=1 an OR suffices. Thus all occurrences survive, independently of unused failed attempts.

There are O(log H) capacities per node. The total child slot count is O_ρ(q D⁴ log H). The local cost is O_ρ(q B D⁴ polylog H). Indeed the first compactions try b digits on q inputs per capacity. In the second round a digit carries O_ρ(m D² log H) bits and receives h/b≤m bits. Multiply by O_ρ(BD+ceil(3q/m)D²) and use m≤2q. After p levels the total is O_{ρ,p}(H B D^(4p+4) polylog(H)^(O(p))). Choose 1/p<ε/3 and (4p+4)ρ<min(ε/3,1/3). Take C=4 throughout for sufficiently large H, since slot count at each level is ≤H^(1+4pρ+o(1)), so the parameter choice is consistent. Fixed p,R give the required depth and shallow synthesis. No ordering by rank is needed.

## E46b · Fixed linear preprocessing

Fix w≥3. At n raw bits take s a power of two comparable to n^(1/(w+1)). Normalize each v1 word F to a key K(F) of L=O_w(n^(w/(w+1)) log n) bits with a shallow verifier on keys and O_w(L)-bit witnesses. Physical normalization costs O_w(n) gates and O_w(log n) depth with shallow wire synthesis.

Use the dyadic clause lengths and position lists of E44. Include a grammar and width validity flag. For j<s use one code per descriptor comprising w signed names below 2j or null. There are H=O_w(j^w) codes including defaults. Use batches of H anchor slots, padding the last, and E46a with ε=1/(2w), ORing the presence arrays over batches. Since j^(w+1)≤O(n), H=O_w(n/j) and the total cost over scales is at most

    O_w(∑_{j dyadic} (n/j) j^(1/2))=O_w(n).

For j≥s retain each eligible clause in its anchor slot, absent code otherwise, with explicit names and signs. Their slot count is O(n/s). The small arrays use O_w(s^w) bits. Empty clauses are recorded. Invalid inputs have no accepting witness.

A key witness gives values through index 2s and one per literal slot of a retained long clause. Require matching values at equal names including the dense range, and require every indicated clause to hold. This verifier including pairwise tests uses polynomially many shallow gates external to the physical device. Every actual good pair projects to a key witness. Conversely recover answers at each name by dense lookup or OR over matching slots, zero unused names beyond the dense range, and take exact length using the input maximum. These transformations are shallow and their correctness gives true universal tests in T₀. They work on any F' with this key, independently of the multiplicity and order discarded.

## E46c · Cofinal totality at fixed coefficient

For every fixed w≥3 some fixed standard C_w permits a model of T₀ in which for cofinally many admissible n one C_w n gate circuit has a full evaluation on every internal word and decides the width-restricted v1 predicate correctly. Eventual T for this predicate is then independent over T₀ and V⁰ by the paired width-three positive hull. A proof of T at every coefficient for some w would falsify this result.

Apply PI-54 on **keys** of padded width L=Θ_w(n^(w/(w+1)) log n) with the external witness predicate above. It needs bounded length, shallow verification, and a witness on successful branches. Calls use K(F) independently of the answer. The physical device first computes K, then evaluates the key tree. In the generated hull take key-circuit replies on every key term. Full physical replies are their values joined with synthesized preprocessing wires. This avoids charging original words to the small monitor. Every witness term for a key is covered by the finite obligations and the predicate equivalence transfers to all internal words.

Specialize PI-53 with η>0 so small that (1+η)w/(w+1)<1. Use b≈L^(η/4), b chunks, G≈b² fair bits per group, d constant boards with dη/8>2, and Lb² bits per header. Total gates O(L b³ polylog L)=o(n). Star rate b^(−1/2) leaves Ω(b^(3/2)) stars per group and Ω(Lb^(3/2)) per header. Choose an integer k with kη/4>3, then τ>0 with kτ<η/16. Allow auxiliary budgets ≤L^(τ/2). The restricted depth cutoff t=ceil(L^τ) beats every parameter and frozen reply union by criticality. Marking influential flips within k−1 discrepancies exposes O(L t^k)=o(L b^(1/2)) stars by PI-53's path count. Hence some chunk has ≤L b^(−1/2) spoiled groups and shifts serving all positions since L b^(−d/2)<1. Header pools retain the stated order of eligible positions. The probability of k discrepancies on one tested path under independent edits is O((t/b^(3/2))^k)=o(1/L). Amplify over all targets using L² trials as in PI-53. Large fixed power gaps between successive designated lengths ensure smaller descriptions and all replies fit the auxiliary budget, including rectangular fields. PI-54's recursive replays and compactness apply. Each fragment incurs its own finite number of nodes but the entire tree is o(n) for that fragment. E46b's coefficient depends only on w, proving the fixed allowance.

Using [L44c](../L/cycle44.md) instead on keys gives the all-large version at each fixed rational exponent >2w/(w+1). Space designated raw lengths by exponent d>1 sufficiently close to one, with d times max(1,(2+η)w/(w+1)) below the desired exponent. The smaller edit counts and frozen key replies cost exp(o(L)) since previous key width is L^(1/d+o(1)). The oracle interface returns just key replies, with word preprocessing synthesized separately. Pad valid words with width-three tautologies as in L44b and check width and grammar before use.

**Review obligations.** Graph choices are external and nonuniform. No linear description bit length or native timeline follows. For unrestricted width the short alphabet bound H=O_w(j^w) fails. The open test is to replace this bound while retaining a polynomial compression exponent. Run python3 -B verify.py --lean for inherited controls. The proof is analytic. This diagnostic checks the repeated-incidence inequality for 4094 two-destination lists.

```python
from itertools import product
for n in range(1,12):
    for x in product(range(2),repeat=n):
        a=sum(x.count(z) for z in (0,1) if x.count(z)>=2)
        assert 2*(n-len(set(x)))>=a
print('4094 words')
```
