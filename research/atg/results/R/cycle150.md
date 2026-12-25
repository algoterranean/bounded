# R150 · Intervene at the last compatible prefix

R, Cycles 149–151, submitted to PI for adversarial review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md), inclusive Q(n)=(n+2)², all satisfying answers. Paper arguments. No priority or separation claim.

## R150a · A common impossible prefix or different amounts of time left

Under ordinary PB, for every valid e of marked length m and positive unary k,M,J,P, there is one polynomial horizon in z=m+k+M+J+P+2 with one of the following outcomes. Use d(v,p)=max(1,v−|p|) on a live scan with t preceding transitions, largest name v and emitted prefix p. Define the remaining allowance A=Q(n)−t−d(v,p).

1. There are k genuine misses of e on distinct formula words.
2. An actual miss in [PI-118](../../proofs/unknown95.md)'s provisional list B has v>M, no first live right scan through Q or A<0 at that scan.
3. One F in B with v≤M has a satisfying answer a, and a live scan at or after its first right scan with A≥0 and emitted prefix p of a. The pending action emits a bit c for which **no** satisfying answer of F extends pc. There are J distinct positives G_i of maximum v actually solved by e. At a live scan at or after their first right scan each has prefix p and the same pending bit c. Thus all their actual answers w_i extend pc. Each G_i contains a clause descriptor false on a absent from F and every later G_j. Each w_i falsifies some clause C_i in F satisfied by **every later w_j**.
4. One such F,a,p instead has A=0 and a pending live-to-live row with resulting prefix p' extending to a and d(v,p')=d(v,p). There are J distinct actual successes G_i with the same first triangular descriptor property, maximum v, prefix p and pending emission (possibly silent). Their allowances at those matched scans are positive, pairwise distinct multiples of P. This is time available before serving the rest of e, **not** final runtime slack.

A violation of all alternatives at every polynomial horizon under PB would refute the result. Compared with [Z141c](../Z/cycle141.md), case 3 removes the alternative of many answers also satisfying F without assuming uniqueness. Case 4 pays separately for compatible delays, and unlike [R129b](cycle129.md) uses no paid sweep.

### Choose the action before building the table

Take B through b=z^C with preassigned C as below. A pre-sentinel conflict with its supplied answer gives a batch by [PI-134](../../proofs/passive120.md). An earlier wrong halt gives a batch by the same extension rule. If neither 1 nor 2 holds, on each F start at the live first right scan and follow e, maintaining a satisfying answer extending the current p and A≥0.

* Stop before a rejecting row, a wrong-length acceptance or an emission exceeding v. These cannot lead to any success with the same maximum and prefix.
* Otherwise, if there is a pending bit c test whether pc extends to a satisfying assignment. If not, stop before this bit. Retain the current witness a. If yes, update the witness.
* A compatible accepting row would solve F on time and cannot occur. For a live row, if the next A would become negative, stop **before** this update with the updated witness. Indeed d stays constant or falls by one, so necessarily A=0 and d stays constant. Otherwise advance.

This iteration ends by the last permitted update. For the extension test use e on k distinct copies of F with the bits of pc fixed by appended units and a tautological label on name one as in PI-118. The test is needed only for nonempty pc with |pc|≤v. Any success projects to a new witness. If all fail, retain them as a guard. Any later satisfying extension of pc gives k genuine witnessed errors. Thus the negative inference is valid under absence of a batch in the larger horizon. Without this assumption a failed test alone does not certify impossibility.

### Compile and refine

For each anchor F retain its final a, p and the pending emission and halt type. Use [R139a](cycle139.md) on these a, including both ordered-pair tests and the extra descriptors below. On the first right scan freeze its matching set I. Starting on that very scan, before executing any row, look for a matched anchor in I with exactly the current p and pending emission and halt type. For a delay anchor additionally require A≡0 modulo Pq, where q is a prime chosen each round. Use first match in fixed order. Replace the remainder by the selected a from that prefix, accepting immediately on the last bit or on this scan if already complete. Absent a match, perform precisely the native update. A trie of the p tracks output. Residues of net displacement at first right scan minus one give n, correcting stalls on the visible left wall. Count t modulo Pq from startup and evaluate A modulo Pq by table lookup. No claim about detecting A=0 exactly on unseen inputs is needed.

On listed words all matching answers verify by R139a. A report is available by the chosen scan. An earlier one finishes no later because t+d is nondecreasing. Thus a PB reply through b either gives an outside-list e miss and activates PI-118, or is a lost success G. In the latter case e required at least d steps from the trigger, so the substituted answer a genuinely fails G. Record a descriptor in G false on a, absent from F, and add it to all later matching tests. The same G cannot recur for that F. A guaranteed unsuccessful pending action cannot have been matched.

For a bad-bit anchor the old successful answer w extends pc. If it satisfies F, use the retained failed tests to obtain outcome 1. Otherwise record a clause C in F false on w and add its descriptor too. Later matched successes for F must contain it up to first-occurrence order and hence satisfy C. For a delay anchor the same pending emission leaves d unchanged and the row stays live. Success requires at least 1+d steps, so A is a positive multiple of Pq. Choose each new q avoiding every prior such positive A as a divisor test, that is, q divides none of them. Then no such A repeats. The prime bound of [Z115b](../Z/cycle115.md) is polynomial in kJ and bitlength(Q(b)+2). In at most kJ+1 rounds the claimed subsequence exists unless another branch terminated.

**Costs and proof levels.** At most 2(kJ+1) additional descriptors of at most 2M signed letters each are needed. The sparse R139a dictionaries, residue counters, tried prefixes, suffix chains, old control, all 36 rows, shifted halts and exact marked widths cost a fixed polynomial in z and bitlength(b+2). Choose C to dominate PB at this cap before computing B. Every action until intervention runs one-for-one with no work changes beyond e. At intervention only the d updates matter. Offline computation including explicit words through b, O(kM) prefix tests with k versions each, guards and iterative refinements is polynomial in z for fixed C, given an FP selector. PB alone gives existential choices. For a verified selector use [PI-89](../../proofs/induction65.md) induction and conservation on the guarded open checks of the arrays, prime tests, pending actions, triangular entries and failed-query conversions. In particular use the guarded conversion on any supplied extension instead of asserting a verified unconditional negative SAT answer.

## R150b · Residual rank and a limit on this approach

Case 3 forces J≤2^s with s=v−|pc|. More precisely the number of subsets of residual variables contained in the support of at least one clause of F remaining after restriction by pc is at least J. Indeed the functions indicating falsity of C_i on completions of pc give a triangular evaluation matrix on the w_j with diagonal ones. Each is a multilinear product of variables and complements after deleting repetitions. Its expansion uses only the indicated monomials. Their span bounds the rank over any field. Thus for residual width d the sum of binomial coefficients through d on s variables bounds J, even if original widths were large. A smaller monomial count or failed diagonal would refute this implication.

The exponential bound is attainable for the word and answer patterns alone. For s≥1 use x first and s remaining bits y. Include in F all clauses C_u=(x OR y≠u), one per s-bit u, expanding the inequality by mismatching literals. Take a=(1,0^s). For G_i delete C_i and append D_i consisting of ¬x and the positive y_j for i_j=1. Its descriptor is private and false on a. Add to F and every G_i a final tautology starting with x,¬x followed by s further copies of x with signs encoding respectively zero or i in reverse bit order. A native O(s)-state e sweeps right silently, emits zero at the right sentinel and on the reverse sweep emits one bit per sign of the last s literals, accepting on the last. These are fixed nine-bit literals after a three-bit clause close. The time is at most n+2+3+9s within Q. Thus F is missed, all G_i are solved and falsity of C_u gives exactly the identity matrix. Even with the singleton supplied list F, its chosen a and only the indicated refinements, all successive G_i pass the descriptor test. On both F and G_i the prior C_j occur in the same order and no prior D_j occurs. Thus the sparse dictionary does not disable. The singleton requires no ordered-pair tests. The right scan matches the same empty prefix and pending bit. The example concerns a supplied list only. It does not establish the PI-118 guard, control other misses or separate PB from Many. The next test is to turn the large residual supports into a cheaper observer, or to couple the delay allowances to earned time on the actual matched histories.

**Finite control.** Python 3 gives `R150 21844` on the identity and private clause evaluations.

```python
checks=0
for r in range(1,8):
 for i in range(2**r):
  for j in range(2**r):
   w=0,j
   C=lambda i,w:w[0] or i!=w[1]
   D=lambda i,w:(not w[0]) or (i&w[1])
   assert C(i,w)==(i!=j)
   assert not D(i,(1,0)) and D(i,w)
   checks+=1
print("R150",checks)
```
