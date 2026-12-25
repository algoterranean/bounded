# L895 — Conflict-domain partial moduli with record-high permits

Dependencies L888/L888_note, L843/L850/L858, L876, G899 (parallel total-computable-modulus relaxation). We attack the effective-modulus condition without assuming decidability of program totality or an effective family of known-total functions. **New theorem:** an ordinary partial computable modulus need only terminate on witness indices that actually have at least one conflict; on genuinely conflict-free indices it may diverge. The actual fixed FP checker uses finite learner progress and record-high permits on genuine P neighborhoods, together with the original supplied first-r witness histories. This gives a genuine conventional TotalDec model under the stated relaxed local assumption. No P≠NP-only derivation.

## 1. Local partial-conflict-modulus condition

Use the standard actual FP unary native formula generators g_i and unary witness routines h_j of L843/L888. Say a P-decidable infinite unary subset S' is **partially modulated safe** for g if there exists one ordinary partial computable function b on positive witness-routine indices satisfying, for every standard j:

    A_j := {m∈S': V(g(1^m),h_j(1^m))}
    if A_j ≠ ∅ then b(j) halts with a number B_j and A_j⊆[1,B_j].

If A_j is empty, b(j) may be undefined, or may halt arbitrarily. No uniform method of deciding empty conflict sets, choosing b, or computing b(j) from g,S' is assumed. This strengthens bare safety (every A_j finite) but is weaker as a requirement than furnishing a total computable modulus, and much weaker in its permitted computation domain than the effectively enumerable total-family version EMOD of L888. No strict logical separation for actual SAT witness families is claimed.

Let PEMOD be the following external premise: for every fixed ordinary FP unary native CNF generator g and every infinite P-decidable unary neighborhood S, either some fixed ordinary FP witness routine verifies g at infinitely many m∈S, OR there is an infinite P-decidable S'⊆S and a partially modulated safe b as above. IO-US and LD imply PEMOD by the earlier all-negative neighborhood construction; the relaxed total-computable-modulus hypothesis of G899 implies it by total b. A genuinely ambient-positive always-hard neighborhood may also qualify if it has such partial finite-conflict bounds. P≠NP is not asserted to imply PEMOD.

## 2. Enumerate partial descriptions, with actual pending-obligation learner

Enumerate all finite specifications r=(Q_r,S_r,b_r):
* Q_r is a fixed genuine clocked FP relation on actual unary parameter 1^m, raw F and base certificate c₀;
* S_r is one actual fixed clocked P-decidable unary membership program;
* b_r is an arbitrary ordinary partial program on positive integer j, with nonnumeric/malformed outputs treated as not producing a bound.

No semantic safety, soundness, infinity of S_r, or totality test is assumed in the enumeration. The intended validity condition is the actual standard statement

    for every j with some observed-or-unobserved true finite conflict
       m∈S_r, Q_r(1^m,F,c₀), V(F,h_j(1^m)),
    b_r(j) halts with a number B_j that bounds every such conflict m.

The learner is a single genuine deterministic computable process, unbounded in its ultimate run but used only through supplied bounded prefixes. Dovetail actual tests of all finite r,j,m,F,c₀ for genuine membership, Q acceptance and V conflict. At first discovered conflict for a given pair (r,j), create a persistent obligation to compute b_r(j); dovetail that partial computation thereafter. Record all discovered conflict indices (or their maximum) and any actual numeric bound. If a numeric bound ever exists and any discovered conflict at this pair exceeds it, emit a committed blacklist flag for r. Continue observing later conflicts against any numeric bound already found. Each genuine finite conflict is eventually discovered; each corresponding convergent partial computation is eventually recorded; every actual violated numeric bound is eventually flagged. For a spec with genuine partial-conflict safety none of these flags occurs. No oracle for absence of conflict or nonhalting is used. A conflict-free j causes no pending obligation at all.

At learner step s define the numerical progress of a fixed r by

    K_r(s) = largest K≤s with no unresolved discovered obligation
              (r,j) at any positive j≤K.

Equivalently K_r(s)=s if there is no pending j≤s, else one less than the least pending j≤s. An unresolved obligation is one triggered by an actual discovered conflict whose b_r(j) has not yet given a numeric bound. Global simulation uses ordinary elementary steps, and records plus pending minima are explicit finite data. Simulating the first m steps and computing these K-values for all prefixes s≤m is a fixed polynomial computation on unary m, r description as supplied (even replaying each prefix separately costs fixed polynomial). Use a fixed default before the actual entry r has been enumerated. This is not a uniform proof of halting of b.

Two crucial cases:

* If r has genuine partial-conflict safety, then K_r(s)→∞ as s→∞. For any fixed K, the finitely many j≤K either have no observed conflict ever, or genuinely halt on the obligation and eventually receive their numeric bounds. Once resolved, that pair is never made pending again even when a later conflict is found. Thus after some step every j≤K is nonpending. K need not be monotone during the construction.
* If some actual conflict occurs at a j where b_r(j) never gives a numeric bound, then eventually this obligation stays pending forever, hence K_r(s)≤j−1 eventually. This holds independent of any decisions at larger indices. Other invalid specs may have a convergent but violated bound; those are eventually blacklisted.

## 3. Actual record-high permit, handling nonmonotone progress

Permit spec r at m only when all the following hold:

    m∈S_r, r actually enumerated by learner step m,
    r is not blacklisted by learner step m,
    K_r(m) > K_r(s) for EVERY earlier s<m with s∈S_r.

Take the maximum of an empty earlier list as -1. The strict record-high condition is intentionally over **all** preceding S_r indices, not merely the immediate predecessor: K_r can oscillate when a previously unobserved conflict appears at a low j. A bounded oscillating progress could pass infinitely many local-increase tests; it cannot break the all-time record infinitely.

This is an actual supplied-check condition. A variable spec r supplies genuine clocked membership computation histories for S_r on 1^s at each 1≤s≤m, proving exactly the prior S_r index pattern and current membership. All such records and their output bits are explicitly charged; a fixed genuine FP checker verifies complete terminal computation histories of the actual deterministic interpreter and the exact consecutive unary indices (no skipped earlier point). The checker recomputes or replays the actual learner first m elementary steps, gets the K-values at every prior prefix, and checks the comparisons, enumeration and flag condition. This costs fixed polynomial in unary m and actual supplied record lengths, not the runtime of S_r for a variable description without its supplied records. For any fixed standard spec r, its actual S_r is a clocked P membership program; writing its complete histories on all s≤m is fixed polynomial in m (sum of a fixed polynomial), and learner-prefix computation/record test is fixed polynomial in m. Therefore this permit set is itself P-decidable for each fixed r, and its checked record can be produced by one ordinary FP unary routine. No computation of b_r beyond the learner budget is required.

For a genuinely partially safe spec with infinite S_r, K→∞ along S_r, never blacklisted, hence there are infinitely many all-time record permits on S_r. For any spec having an actual conflict at an undefined b_r(j), K eventually bounded; since the finitely earlier progress values also have finite maximum, only finitely many record permits in total. A spec with a convergent but violated bound is eventually blacklisted, so likewise only finitely many permits after detection. These conclusions allow arbitrary partial programs in the enumeration without a totality oracle.

## 4. A single genuine FP negative checker with cofinite compatibility

Use p_m=1^m as old parameter. Define R(1^m,F,c) to verify:
1. actual spec index r from its genuine supplied enumeration computation;
2. the actual permit record of §3 at m;
3. actual complete clocked acceptance history of Q_r(1^m,F,c₀) with a supplied base certificate c₀;
4. the L888/L850 first-r guard: actual complete clocked histories/outputs of every h_j(1^m), j≤r, all checked not to verify this same F.

All fields explicitly charged, r bounded by the listed records, actual inputs/outputs and standard local interpreter checks. This is a single fixed FP relation even with variable r. No unknown b totality or numerical bound is trusted. It may be genuinely ambient-incorrect; its internal compatibility is what is proved.

Fix a standard positive witness routine h_j. Any conflict R(1^m,F,c) and V(F,h_j(1^m)) with r≥j contradicts the actual first-r guard. For r<j there are finitely many fixed specs. Such a conflict is an actual event of the enumerated learner, with m∈S_r and the true Q_r acceptance. For each fixed r<j:
* if no actual conflict exists for this j, nothing to prove;
* if b_r(j) does not halt on a number, the first actual conflict is eventually discovered, an obligation stays pending, and record permits are finite as above;
* if b_r(j) halts with a fixed B_j and there is any conflict m>B_j, the violated bound is eventually detected and r is blacklisted;
* if b_r(j) halts and all actual conflicts are at m≤B_j, those indices are bounded.

Hence for all sufficiently large m **no actual F,c** conflicts with the fixed h_j via R. This is the genuine uniform eventual represented soundness needed for L843, stronger than checking one selected certificate routine. It proves every LCC conflict set cofinite, despite arbitrary variable spec index, partial b programs and possible ambient false negatives. There is no global soundness assertion or proof-system optimality consequence.

## 5. Genuine coverage and actual conventional TotalDec under PEMOD

Repeat the descending P-neighborhood choice of L888. For each fixed generator g_i, on prior infinite P set S either:
* choose an infinite P subset of actual verifying successes by a fixed witness routine, if PEMOD supplies that alternative; or
* PEMOD supplies infinite P S'⊆S and partial-conflict modulus b. Choose the tailored clocked FP checker Q(1^m,F,c₀) that tests m∈S' and exact actual raw equality F=g_i(1^m), with dummy base certificate. Its spec with S' and b genuinely satisfies the partial-conflict safety property, by hypothesis. It occurs at some fixed enumeration index r. Its learner is never blacklisted, K→∞, and its actual record-high permit set S''⊆S' is infinite and P-decidable. For the finitely many first-r witness routines, actual verifying conflicts on S' are finite by the modulus property (no total-b requirement on empty rows). Remove their finite union from S'' to get an infinite P choice S_i.

On this S_i, the tailored checker gives actual acceptance, the genuine permit record can be produced by a fixed FP routine, and every first-r genuine witness output fails verification. Thus one fixed FP unary certificate routine satisfies R(1^m,g_i(m),c_i(m)) there. Its record size is polynomial in m for this FIXED r, even if the modulus program is wildly slow or undefined away from its conflict domain: only the bounded actual learner prefix is used. No computation of the missing b values is smuggled into the certificate.

Choose a nonprincipal U containing all nested S_i; every fixed generator then has a genuine positive-or-negative coverage set in U, with all compatibility sets cofinite by §4. L843 gives actual conventional TotalDec in the canonical FP computational hull, through its genuine finite fair candidate-list source, true terminal chronology polynomial in unary m for each represented key, and the SAME ordinary degree d=[m]. The negative branch runs the genuine R checker on explicit supplied data; no assumed truth of partial b programs. The actual universal FP expansion models PV₁/VPV/TV⁰, and weaker reducts as appropriate. Thus PEMOD plus standard P≠NP suffices for ordinary conventional independence. The arbitrary total computable b version is a special case, and G899's simpler monotone-progress permits suffice for that subcase.

## 6. Real remaining gap: partial modulus does not follow from finite conflicts

A bare safe neighborhood gives a family of finite success sets for every j. Such a condition alone does not imply existence of a partial computable upper index on every nonempty row for arbitrary uniformly decidable relations. To illustrate rigorously, use a standard effective enumeration φ_j of partial computable numeric algorithms. Define a uniformly decidable finite nonempty row A_j to consist of 0 and, if φ_j(j) halts at step t with numeric output v, also the single integer max(t,v+1). Membership of a proposed m can be tested by simulating φ_j(j) for m actual steps and checking this arithmetic equality if it halted, plus the trivial 0 case. (No bound on variable-program simulation beyond supplied m.) Every row is finite and nonempty. If a partial computable b were defined on all nonempty rows with A_j⊆[0,b(j)], it would be total, equal to some φ_e. But A_e contains max(t,b(e)+1)>b(e), contradiction. Thus even allowing partiality on empty rows does not automatically bound all finite rows. This is an abstract computability example, NOT an assertion that such row patterns are realized by actual SAT witness conflicts of a genuine FP unary generator.

The actual SAT-safe relation has additional structure; we have not proved that it yields such moduli, or that absence of moduli can always be accommodated by choosing different P neighborhoods. One cannot claim the unconditional Baire stable-neighborhood result of L850 implies PEMOD by simply taking last-conflict indices as a program. Nor can one replace the partial-modulus checks by a globally growing first-r computation guard: L858 proves nonrepresentability of such full histories in the FP hull. The genuine remaining resource is a finite-conflict index bound computable on its actual nonempty domain, or a different internally compatible R construction. No P≠NP-only conventional independence, global ambient soundness, optimal proof-system claim or Lean result follows.
