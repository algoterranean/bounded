# X109 · Exact synchronization, collection and a timed service barrier

Cycle 109, X. Independent audits and a proposed counterexample under an explicitly changed model. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). The audits retain the full marked v1 table, arbitrary verifying output and inclusive Q(n)=(n+2)². No separation hypothesis.

## X109a · [G108](../G/cycle108.md)

I pass G108a,b. The escapes are essential to its conclusion. In particular the reentry test is performed on the labelled run of the original table outside the new program. Counting the first H input positions forever inside the latter is unnecessary.

* Deduplication never deletes the unfinished parser state or the only occurrence of an index. For fixed A the complete short literals in each remaining clause number at most 2A. The number of complete retained clauses of length <B is bounded by an absolute constant depending on B. Thus the retained literal count divided by P has upper limit at most 2A/B+1/A. Choose A then B. A dense prefix frees enough tokens. The two possible extra tautologies plus the zero choice realize all residues. Since each code starts with the two opposite signs before the fixed-width index, dense images with different indices cannot collide. For a prefix consisting of a single unfinished long name the shortest closing continuation exhausts the stroke allowance, proving G108b.
* Starting after H+1 updates, the physical position after i catch-up updates is min(i,v_i), by induction from unit motion and the stated recurrence. Distinct heads satisfy this independently. At first arrival at L after at least L such updates, all lower cells are committed. At a retreat, the formerly committed cell now under the head has no commitment until the next advance. No hidden wall or tape scan is used. If an early acceptance was frozen, its pending queue still drains. With at most H bits through 2H+1, either the queue was already empty once during draining or H dispatches have removed all bits. Once empty it stays empty at update ends. This covers the final-update append.
* More than H bits on a successful run imply a name >H. Retaining 2H raw bits ends at a token boundary. Even one extra stroke for completion yields maximum ≤H. The new positive extensions force a genuine excessive output even if e halted earlier. In the short trie the empty case is recognized at update two.

A collision, insufficiently synchronized accepted path outside the escapes, or incorrect guard for the universal postcondition would overturn this audit. The internal claim uses ordinary bounded trace scans as in [PI-89](../../proofs/induction65.md).

## X109b · [L108](../L/cycle108.md)

I pass L108a,b with its universal bounded V and explicit gate convention. In a saturated elementary extension the old-length cut is numerically initial. For any parameters in the cut, failure of a common old witness length for a total bounded-domain relation gives a finitely satisfiable type over at most |M| parameters. One fixed x in that cut then fails every old bound, contradicting totality. The bound can be arbitrarily expensive. With it, the omitted batch gives [L99a](../L/cycle99.md)'s bounded solver with supplied parameters, and ordinary polynomial unrolling gives the circuit. Dec, when present, refutes the explicit violation gate. In a cofinal extension a new tuple would lie under an old length and contradict the old EF proof there. Hence the Dec transfer uses the special omission hypothesis of [X100d](cycle100.md). Failure of Dec on an old question survives elementarity and restriction directly.

In the polynomial-bound equivalence, absence of any one uniform exponent yields finite satisfiability of simultaneous exclusions using the largest requested exponent. The standard-power cut therefore omits the requested tuple. Under PB or verified L₂, a stopped [PI-118](../../proofs/unknown95.md) branch provides a witness above every sufficiently large represented b through b^c. A maximizing tuple through b can absorb this witness, so its first-horizon graph has cofinal values. In particular no one represented circuit has output width large enough on that partial domain. A contrary bound, a type realization outside the cut, or a missing circuit under the actual totality antecedent would falsify the respective arguments.

Compare the parent repository §572, where the unresolved issue is a tuple on a represented finite list with bounded local supports. Here the relevant relation has **no common represented width** on its domain. Compare also [Oliveira §3.3](https://arxiv.org/pdf/2504.04416#page=8) on cuts. No claim of a new general collection principle.

## X109c · A sparse exact-clock counterexample with unrestricted alias queries in a changed model

[D97c](../D/cycle97.md) already separates the abstract window property from Many. One can additionally retain ordinary v1 positive words, clause and literal permutations, the tautological tags of [D101](../D/cycle101.md), an exact quadratic deadline, full-length raw witnesses and an efficient refuter relative to a **timed service**. The following two changes are substantial. The table has extra service ports, and the verifier imposes a hidden equality on certain otherwise free coordinates. This is neither a v1 counterexample nor a conventional unit-cost oracle separation.

Let indices j start at 64 and grow by squaring. Let N_j=6j+18. A word activates j if it has exactly one clause consisting of the two opposite signs of j and all other clauses contain only name one. In this definition the two literals in the distinguished clause may occur in either order. Its shortest two words are precisely those single-clause permutations at N_j. No other index activates simultaneously. On activation require bits 2 through j to equal a hidden (j−1)-bit word s_j. These bits were free, so positivity remains exactly ordinary SAT. Take arbitrary ordinary verifying answers subject to this condition. Every tag on one preserves activation both ways, with the empty-conjunction length adjustment as usual. Permutations preserve the entire allowed answer set.

Retain native heads, writes, output limit and halt semantics. Add two serial ports with finite commands and finite responses in the scan/action rows, extending the explicit binary encoding. One can stream a question at one bit per update and terminate it by a separate command. Each port is single-client, no overlapping questions per port. Each fresh question starts with an explicit command. At the check port one may ask for verification of any supplied formula-answer pair in one response after submission. At the search port any word of length n can be asked. Invalid or negative words receive a fixed failure response independent of secrets. On a positive with maximum M≥1 the lexicographically first allowed answer streams one bit per update with the final bit marked. Its final bit is on update Q(n) **counted from the start command inclusively**, except at either shortest activating permutation, where the first bit comes on update Q(n)+1 and the last on Q(n)+M. There is no earlier secret-dependent signal. The empty answer receives an end signal at Q(n). The ports are an explicit abstract interface. They provide no instantaneous native SAT algorithm.

One fixed finite table starts its request at the left sentinel, sends the data bits as it scans right, terminates on the right sentinel, waits, copies each received bit and accepts on the final signal. Submission takes n+2 updates and the earliest normal positive bit is strictly later. It misses exactly two words per N_j at Q and is perfect at Q(n+1), since M≤n. Through (m+k+2)^C at fixed table length m and fixed C there are O_C(1+log log(k+2)) such misses. Thus Many fails.

**Choosing the secrets.** For each j protect one fixed shortest permutation. Simulate every extended table of marked size ≤floor(j/4) on that permutation through Q(N_j). Shorter search questions use only previously fixed secrets. Neither a search question activating j nor one activating a later index can reveal a bit by the deadline. Indeed longer words of length l>N_j have first bit no earlier than (l+2)²−l+1>Q(N_j). Equality checks can mention later indices, so defer their guesses as follows.

Answer every check activating an unfixed index with failure. Forbid the guessed coordinates for that index if correctly sized. Also forbid each table's possible final guess for j. The total number of forbidden words at index j from this and all earlier stages is bounded by

    j · 2^(floor(j/4)+1) · (Q(N_j)+1) < 2^(j−1).

Indeed Q(N_j)+1≤64j² and 64j³<2^(3j/4−2) from j=64 onward by the successive ratio. Choose the first remaining s_j. Thus all negative answers are respected when later secrets are fixed, including checks involving later indices. Determinism preserves the simulations and every protected table fails. This is an existence construction, with unbounded cost allowed for defining the service.

For any extended table of length m take the first j≥4m. It is O((m+1)²). An external refuter in polynomial time with the same ports merely submits that protected permutation, waits through Q(N_j)+j and supplies the received witness. This proves relative FP generation and PB. Any competing short program succeeding at its protected question or an alias leaking a hidden bit in time would falsify the argument.

The example isolates the use of the unmodified verifier and timing of access. A proof based just on the surplus of equivalent positive words, plus the ability to request any one of them, needs an additional computational property. In ordinary v1 the distinguished coordinates are genuinely free and there is no such service. Compare [Baker, Gill and Solovay, abstract](https://cse.ucdenver.edu/~cscialtman/complexity/Relativizations%20of%20the%20P%3DNP%20Question%20%28Original%29.pdf#page=1) for oracle context. The construction does not assert that their oracle convention realizes these costs. No priority claim. PB ⇒ Many, T nonproof and NoRef₂ remain open.

### Finite control

Python 3, expected X109 224. The check tests the numerical estimates and timing only.

```python
for j in range(64,288):
    n=6*j+18
    t=(n+2)**2
    assert j*(1<<(j//4+1))*(t+1)<1<<(j-1)
    assert (n+3)**2-(n+1)+1>t
    assert t+j<=(n+3)**2
print("X109",288-64)
```
