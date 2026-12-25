# G899 — Partial-index progress permits remove the effective-total enumeration restriction from EMOD

Dependencies [L888](../L/cycle888.md), [L843](../L/cycle843.md), [G892](cycle892.md). We improve the effective-modulus branch of actual canonical TotalDec. L888 EMOD required moduli from an effective family of programs whose totality is guaranteed syntactically. Such a family need not dominate all ordinary total computable functions. We now enumerate arbitrary partial programs, without requiring any effective totality test, and make partial ones eligible at only finitely many index lengths. The essential new ingredient is a **genuine progress permit tied to the actual P-neighborhood**, not a timeout test for eventual totality.

## 1. The weaker premise CMOD

For each fixed FP unary native CNF generator g and each infinite P unary set S, assume either some fixed FP witness routine verifies g on infinitely many indices in S, or there exist an infinite P subset S'⊆S and an ordinary TOTAL COMPUTABLE numerical function b(j) such that

    m∈S' and m>b(j) implies NOT V(g(1^m), h_j(1^m))

for every standard j and m. The fixed h_j enumeration contains all actual clocked FP unary witness programs as in L843. We call the premise CMOD. Each b may be any total recursive function, not necessarily from one common effectively enumerable total family, not necessarily uniformly obtainable, and not necessarily efficient. This is weaker in implication than every chosen L888 EMOD condition; no strict separation between premises is asserted. Bare safe-neighborhood existence only gives each individual row finite, not a computable bound on all rows.

**Theorem. CMOD suffices for genuine canonical FP-hull ordinary TotalDec at the actual covered endpoints, with both native first-terminal histories and ordinary d=[m].**

## 2. Arbitrary partial moduli with actual progress permits

Effectively enumerate triples indexed by r≥1:

* ordinary clocked FP query checker Q_r(1^m,F,c0);
* actual clocked P unary membership test S_r;
* arbitrary ordinary (possibly partial) program b_r(j) interpreted as a numerical partial function on positive integer j, with canonical nonnegative binary output. A malformed output is treated as divergence/noncompletion by an ordinary interpreter loop.

No test of global soundness, infinite S_r, or totality of b_r is performed. All literal descriptions and enumeration positions may be checked by genuine supplied interpreter histories, as in L888.

Define a fixed ordinary sequential process for each literal b_r: actually compute b_r(1), then b_r(2), then b_r(3), and so on, **in order**, committing each completed canonical numerical output. Its first t elementary steps have a genuinely measurable number C_r(t) of committed computations. This is not an oracle for b_r; bounded ordinary universal simulation computes C_r(t) in fixed polynomial time in unary t and explicit literal code length. C_r(t) is nondecreasing, and:
  - if b_r is total, C_r(t)→∞;
  - if b_r is not total, its first undefined/malformed index blocks all later commits and C_r(t) is bounded, hence eventually constant.
These claims use a deterministic fixed simulation of the same literal program, not actual execution time depending on the outer certificate.

At m∈S_r, let m^- be the greatest positive n<m in S_r, or 0 if none. Set the genuine P permit condition for fixed r:

    PERMIT_r(m) iff m∈S_r and C_r(m)>C_r(m^-).

Here both bounded simulations start at the same initialization. For any fixed r, finding m^- by traversing 1,...,m−1 and executing the actual fixed clocked S_r has ordinary time polynomial in unary m (its fixed exponent can depend on r); computing both C values is also FP. The actual candidate certificate can include the complete deterministic history of this S_r scan, which verifies that m^- is really the immediate predecessor, rather than trusting an arbitrary older index. The fixed universal verifier checks all supplied chronology, input/output, scan order and terminal fields as in L888. It need not execute a variable-r clock with free cost; the certificate pays for every actual history. For fixed r the history size is polynomial in m. The two m-bounded b-process simulations can be done directly with fixed overhead or supplied/checked.

**Permit lemma.** If b_r is total and S_r infinite, the permitted indices form an infinite P subset of S_r. Indeed C_r is unbounded along the unbounded sorted S_r indices, so between consecutive S_r indices it must strictly increase infinitely often. If b_r is partial, then the permitted set is finite, since a bounded nondecreasing integer counter can strictly increase only finitely many times. If S_r finite, permit finite regardless. This is why the immediate predecessor must be checked: comparing to an arbitrary earlier index could reuse one old completion forever. We never need to know when a program stalls or to recognize totality.

## 3. One genuine negative checker, uniform cofinite conflict exclusion

A separate fixed ordinary c.e. learner dovetails all finite tuples (r,j,m,F,c0), tests actual m∈S_r, genuinely executes Q_r(1^m,F,c0), V(F,h_j(1^m)), and the possibly partial b_r(j). If b_r(j) actually terminates at B with m>B while both Q_r and V accept, commit blacklist r. Dovetail rather than wait for a diverging candidate. If b_r total and the stated safety predicate fails, eventually blacklist r. If a triple's b_r total and safety predicate holds on all m∈S_r, never blacklist. For partial b_r the blacklist need not catch divergence; the permit lemma is the independent protection. At index m recompute exactly the first m actual learner steps, discard partial record; real runtime FP in m with fixed overhead.

The negative certificate relation R(1^m,F,c) checks:

1. actual triple enumeration history/description at r and complete genuine accepting Q_r(1^m,F,c0) history;
2. actual PERMIT_r(m) with supplied genuine deterministic S_r scan and fixed m-bounded progress checks;
3. genuine explicit ordered complete histories of h_1(1^m),...,h_r(1^m), all failing the original V on F, and r bounded by the mandatory number of histories;
4. r absent from actual m-step blacklist.

All checking is fixed FP in explicit certificate, unary m and raw lengths, not an arbitrary uncharged evaluation of Q_r/S_r or b_r. Actual soundness violation checks can themselves be expensive, only the bounded learner prefix is charged in R. Even if some enumerated programs simulate the learner/R, all fixed clocked computations are ordinary deterministic finite step simulations; partial b-process uses only bounded steps where required. No global ambient standard soundness of R claimed.

Fix any standard h_j. For r≥j, explicit first-r guard prevents a conflict with h_j directly. For r<j there is a finite set of possible r. Each one lies in one of three classes:
  (i) b_r partial or S_r finite: accepted PERMIT only at finitely many m by lemma;
  (ii) b_r total with actual violated safety predicate on S_r: eventually blacklisted;
  (iii) b_r total, safety predicate true: any conflict on accepted m∈S_r has m≤b_r(j), a fixed finite bound.
Take the ordinary finite union of the finite exception sets across r<j. Therefore for EVERY standard j, for all sufficiently large m, R(1^m,F,c) implies NOT V(F,h_j(1^m)) uniformly over actual F and c. This is the exact cofinite compatibility needed in L843, including variable selected checker indices and arbitrary certificate routine. No computable uniform bound on the eventual stage in terms of j is claimed or required.

## 4. Actual local coverage and full native TotalDec

Choose descending infinite P sets by CMOD. On the positive alternative, restrict to the actual intersection where the fixed h_j verifies. Otherwise choose actual S' and a total computable b from CMOD. In the triple enumeration choose the fixed r for which S_r=S', b_r=b, and Q_r(1^m,F,c0) actually checks m∈S' and F=g(1^m), with dummy base cert. Every actual conflict on its S' is within the prescribed b(j), so triple never blacklisted. By the permit lemma, its permitted indices are an infinite P subset of S'. Remove finitely many initial m≤max_{j≤r}b(j); this is an ordinary fixed literal finite cutoff (not an effective selection procedure). Every actual first-r h_j fails V on remaining permitted m by CMOD. The complete true triple enumeration, actual S' scan, bounded progress computation, accepting Q_r and first-r histories have an FP unary certificate generator for this fixed r. The new subset is infinite P, and R accepts its actual g(1^m) genuinely there.

Extend the nested choices to a nonprincipal U. Positive or negative coverage on each generator is fixed routine on U-large neighborhood, and all conflicts are cofinite by Section 3. L843 applies with p_m=1^m and the exact R, its finite fair actual native compiler, original V and genuine per-key terminal histories at ordinary d=[m]. Thus CMOD gives actual TotalDec at flat PV1 and corresponding VPV/TV0 and proper reducts; with standard P≠NP conditional ordinary independence. This removes the common syntax-guaranteed total-modulus enumeration assumption, not all remaining effective-modulus assumptions. Under IO-US/LD negative all-ambient-unsat neighborhoods use b=0; independent of the earlier E=NE/NE=coNE/optimal hypotheses.

**New necessary consequence:** Absence of a canonical FP TotalDec model (in particular provability of the actual covered conventional negative sentence) requires one fixed unary g and infinite P S with no fixed witness routine succeeding infinitely there, such that **no** infinite P subneighborhood S' supplies a computable bound on all fixed-witness last-conflict positions. This quantifies over *all ordinary total computable moduli*, not just a preselected primitive recursive/other effective total family. It is a constraint on the actual hard regime, not yet contradiction from P≠NP. The abstract finite-row halting-time example G892 means finiteness alone is not enough; it does not construct such a native SAT family.

## 5. Finite controls and limits

The finite control permit899.py compares event counts along explicitly sparse S sets and confirms each permit consumes a fresh commit once; bounded/partial processes yield finitely many, total growing processes yield more as the observation window increases. It also tests the first-r/blacklist/permit exclusion for finite fixtures. This is checking the finite progress/compatibility mechanism, not proving arbitrary modulus totality or constructing a serialized full native compiler.

No claim of strictly weaker separation between CMOD and EMOD, no effective global choice of all moduli, no elimination of the last premise from P≠NP alone, no external priority or Lean claim.
