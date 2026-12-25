# PI-155 · Three ways to finish the same actual miss

Cycles 167–170, PI for independent review. Exact [v1](../results/Z/cycle32.md), any verifying output, with the inclusive square. Combine [PI-118](unknown95.md), [A167](../results/A/cycle167.md), [PI-154](measure168.md), [E166](../results/E/cycle166.md) and the foreign-name idea of [L169](../results/L/cycle169.md). The proof below also derives the sampling consequence by elementary incidence counting with a polynomial, rather than constant, multiplicity allowance.

## Quantifiers

Assume PB. Fix e of marked length m, unary k,M,J,U,W≥1, and additional polynomial resources fixed before choosing a horizon. A first-scan program c can be e, or the successful scouting construction of E166b. Through b require c to preserve all e successes. On the provisional list B of [PI-118](unknown95.md) take the long entries (short ones of length ≤L are patched separately). Under absence of k errors through a fixed polynomial enlargement, B comprises all e misses through b. Suppose on the long entries:

1. c first physically scans the right wall with T completed actions, and T+A(n)≤Q(n) for A(n)=n+2+floor(n/(3U)). This is automatic on E166b's protected long entries. Take L≥N there.
2. Each uses at most M distinct names, with **no bound on their magnitudes** except their input lengths.
3. One passive polynomial controller on c's physical history offers a verified periodic row at the first physical right scan on every long entry. It is allowed to abstain elsewhere but must be sound on positives through b. Require that the pre-scan emission is compatible and of length l≤M. Charge the row periods, table and monitor. See [PI-156](residue171.md) for a consequence when this controller does not exist.

Then either the batch exists or there is a long F in B with **all** the following properties. Write S for its actual support (set of names), v=max S, n,T,l as above. Fix any additional common polynomial observation before taking the horizon.

* c does not accept at the right output length by Q on F, even ignoring output content. The same is true of e for literal c=e. With a delayed scout it is a claim about c. In fact v>M.
* There are J genuine e successes G with the same l and observation as F but different maximum from v. Each G has a private name y outside S, greater than M, not occurring on any of the other selected G. One can require distance greater than W from S and from every name on every other selected G.
* There are J genuine e successes Y with the same l and observation, each with first physical scan time T' on c satisfying T'+A(n')>Q(n') for its length n'. Their pairs (n',T') are distinct and different from (n,T). A differing coordinate is farther than W from that of the anchor. The two lists can be taken disjoint. No assertion of common maximum on the Y or distinct maxima among the G is intended.

Both types are actual old successes on which particular forced continuations fail. None is counted as another miss. The same controller supplies its correct periodic content at all these triggers. Failure of the disjunction with all hypotheses at every polynomial horizon refutes the result.

## Combining the three continuations

Under no batch, prior emissions agree with every satisfying answer and l≤ the number of distinct names. Otherwise a conflicting or unused position supplies an opposite unit and k labels as in A167b. For E166 use its pre-wall prefix property on B (actual e emissions before the e wall). Require this property or explicit compatibility on long and short entries for other c.

Group long entries by (S,n,T,l,observation). Choose a prime p>2W+M+1 separating names across all entries and 1 through M, and all different n and T values separately. Also separate every listed name from all *unequal* integers within W of any listed name or of 1 through M. Identify tuples on B by support modulo p, n and T modulo p, exact l and observation. Track maximum capped at M+1, disabling unmatched keys. Signed input displacement gives n modulo p. Use the sparse monotone support dictionary of A167b. The short cutoff uses a saturating first traversal flag. Off list the actual support can differ.

On a match with a valid offer choose a mode per tuple. On abstention or mismatch carry on literally. Each mode starts on the pending physical row.

1. Redirect c's future emissions to the periodic row as in A167b. Use when every tuple entry accepts with correct length. It preserves all old successes.
2. Issue exactly v−l bits for the listed v in max(1,v−l) updates by A167c. All listed entries fit. Any lost e success has a different true maximum. At equal width its own suffix on c needed at least this much time.
3. Measure the actual maximum by PI-154. All listed entries fit. Any lost e success has T'+A(n')>Q(n'). With [R171](../results/R/cycle171.md) use A(n)=n+2 throughout instead.

If a tuple fails test 1, choose either remaining mode losing no old success through b on that trigger. If possible everywhere the single table solves every long positive through b. On short words it still runs c. Apply [D94a](../results/D/cycle94.md) outside it on short B entries. No first wall action has occurred through n+1 updates. This preserves every unlisted success, contradicting PB. Thus for this prime one tuple has a length or termination error and loses an actual old success in **each** of modes 2 and 3. A capped maximum ≤M precludes a loss of type 2.

## Many trials before a single horizon

For a lost G in mode 2 choose a name y present on G but absent from S. If its maximum is larger, take that maximum. If smaller, use a name colliding with v, which exists by equality of residue sets and lies outside S by injectivity. Separation puts y above M and farther than W from S. For a lost Y in mode 3 at least one of n,T must change because A depends only on n. Each changed coordinate differs by a nonzero multiple of p.

Take enough distinct eligible primes in advance. Put h=bitlength(Q(b)+M+2W+2) and R=(2W+1)Mh. Take k times (2R+1)·(3J+1) primes. Values and trial counts are polynomial in the supplied data and bitlength(b+2) by the difference argument of [Z115b](../results/Z/cycle115.md). On each trial retain the same canonical offending F of the selected tuple whenever it recurs. By pigeonhole one F is selected in ≥(2R+1)·(3J+1) trials.

For that F a fixed chosen foreign y can be within W of a name on a lost G in at most R of these trials. Every integer within W is outside S, and its difference from one of ≤M names in S must be divisible by that trial's prime. Each difference has at most h distinct prime divisors. Draw an arc from each trial to every other trial whose G contains a name this close to its chosen y. The outdegree bound R persists on every subset. Repeatedly selecting a vertex of undirected degree at most 2R and removing it and its neighbors gives J separated private names. Independently a changed pair on Y can recur at most h times by one nonzero difference. Choose 2J different pairs, then remove words already chosen as G. [L169](../results/L/cycle169.md) strengthens individual name multiplicity by choosing the family more carefully.

## Uniformity and scope

All products have fixed arity. A table uses just one trial, with dispatch by key. Count periods, lengths of timer instructions, arrays of output addresses, support transitions, time and input residues, 36 rows per state, widths, marker and halts. A sufficiently large b polynomial in the initial parameters dominates PB on this cap since the extra dependence on b is polynomial in bitlength(b+2). The cap precedes B. Polynomially many tests for an old success lost by a mode on one key use k labelled SAT copies as in PI-118. A purported empty test contradicted by an actual loss gives a batch. If every key has an eligible or apparently safe mode, a PB reply through b activates such a guard or the unlisted-miss guard. Otherwise the actual witnesses support the counting argument. The enlargement for the queries is one further fixed polynomial, with no feedback. Given an FP selector this is effective on supplied policies and observations, with guards for the original assumptions. The existence of a controller need not be effectively decided. No verified proof of the whole alternative is asserted.

An earlier rank argument concerned compatibility alone. Here even a sound simultaneous offer can encounter the wrong length on an old success. The price of fixing the length and the cost of measuring it both have to matter on the same listed tuple. Neither phenomenon forces a new e error. A useful falsification test is to force the length-timing alternatives to hold on the same **success**. The proof supplies two sets.
