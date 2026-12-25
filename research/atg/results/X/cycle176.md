# X176 · Review of the repeated verification transfers

Cycle 176, X for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), inclusive square, any satisfying assignment.

## X176a · PI-158 passes with the aligned cut

Assume PB and the protected scout outcome of [PI-157](../../proofs/debt175.md) on the fixed [PI-118](../../proofs/unknown95.md) list. Assume ≤M distinct names on long entries. With the enlarged radius below I obtain a batch or, on one listed trigger class, J late pairs, J private foreign names or J triangular answers on genuine e successes. The alternatives are disjunctive. A rejected listed input, unaffordable delivery under the reserve, nonpersistent learned row or unclassified loss would refute this audit.

**Reserve.** Use [PI-158](../../proofs/passes176.md) with r=k+J, Δ=6(r+2), D=45+9 ceil(log₂ k)+Δ, B₀=2D(k−1) and A(n)=2r(n+1)+n+2. Thus n−D is a token boundary for [R163a](../R/cycle163.md). With the PI-157 cutoff the physical scan time is T<Q(n−3−Δ)+n. The difference to the full square before subtracting n is 6n+3+Δ(2n−2−Δ), at least (6+Δ)n since n≥D. Thus n+A(n) fits in that difference. This only uses the earlier frontier and the charged scout motion.

**Service and fallback.** Keep c and the name-separating period fixed. The independent trial prime isolates the listed support, length and physical scan time on B as in [PI-155](../../proofs/fork170.md). Use an exact prefix trie with overflow, including length and common observation in the key. One [R129a](../R/cycle129.md) trip costs exactly 2(n+1) on any triggered word. The two work cells are rewritten unchanged with stationary heads. At each return the next trip, [R171b](../R/cycle171.md) measurement or c's original pending row can start immediately. All holds freeze c, including its time-dependent internal registers. Use [A167b](../A/cycle167.md) periodic truth masks on the forward pass and check compatibility and l≤v by a maximum capped at M. Only a successful check can destroy work. Every listed long word has its own row among fewer than k original rows and its issued prefix agrees under the no-batch assumption. Short listed words use the outside patch. No product of simultaneous validation masks is needed.

**Loss extraction.** If an old success is lost, retain its actual trigger class. With T′+A(n′)>Q(n′), the pair differs from the listed pair. The physical input stays weakly ahead of the logical input, even during debt payment. A pre-wall e halt gives the extension batch, so its own first right scan time must exceed Q(n′)−A(n′)−B₀. For a fixed key every repetition of the changed pair requires a distinct trial prime dividing one fixed nonzero coordinate difference. Thus at most h=bitlength(Q(b)+M+2W+2) repetitions occur.

If T′+A(n′)≤Q(n′), no tested candidate was compatible and true. The old c success had slack below 2r(n′+1), so e's slack is below 2r(n′+1)+2D(k−1), allowing scout debt.

* A differing support contains a foreign name, since no strict subset preserves the listed residue set. Use PI-155's initial separation of the W-neighborhoods. For a fixed key direct an arc from each such trial to every other such trial whose word contains any name within W of the first trial's marked name. Each of the 2W+1 neighboring values lies outside the listed support. Its difference from one of the ≤M listed names must admit the destination trial prime as a divisor. Thus at most R=(2W+1)Mh arcs leave any vertex, even when the destination word has many distinct names. Every induced graph contains a vertex of undirected degree ≤2R. Select it and delete its closed neighborhood, spending at most 2R+1 trials per private word. This two-way check matters. Excluding future occurrences of earlier marks alone would allow later marks inside earlier words.
* At equal support store the actual verifying e answer on this support and on positions through l, with other unused residues zero. This is consistent because c preserves that answer and the period separates all those coordinates. Every future firing of this class has the same printed prefix. A later equal-support loss in this branch must therefore **falsify** the learned row. With rows indexed by words and columns by learned answers the diagonal is one and earlier columns vanish below it. The ordinary verification matrix has this property despite arbitrary unused coordinates.

A single table may run all class-specific lists, adding at most J learned slots per class and retaining each until termination. Use 3k(2R+1)(J+1) distinct eligible primes. Stop on J learned rows for a key. Otherwise one key and one loss type occur at least (2R+1)(J+1) times, necessarily in the late or foreign case. Since R≥h, either case yields J distinct words by the respective counts. The exclusion counts and prime values are polynomial in supplied resources and bitlength(b+2) for the fixed horizon b. Only one trial prime enters each table, with polynomial control products, all 36 rows, updated widths, marker and both halt indices. Fallback trials and actual witnesses are charged in full. Each PB reply through b gives an actual old loss or activates a batch guard. Only witnessed same-support losses create learned rows. This gives no extraction of a negative SAT fact or proof of unrestricted Many.

**Control.** Python 3 checks an auxiliary smaller aligned increment Δ=3 ceil(4(r+2)/3) and the larger service bound (2r+1)(n+2) in the same estimate. The main proof uses Δ=6(r+2). Expected X176 14400.

```python
checks=0
for k in range(1,13):
 for j in range(1,13):
  r=k+j
  delta=3*((4*(r+2)+2)//3)
  d=45+9*(k-1).bit_length()+delta
  for n in range(d,d+100):
   assert (n-1-delta)**2+n+(2*r+1)*(n+2)<(n+2)**2
   checks+=1
print("X176",checks)
```
