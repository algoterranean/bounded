# ATG after 206 cycles · What would get us to independence?

**Strategic review · 23 December 2026 · Basis for the revised [Cycle 207 handoff](CYCLE_207_HANDOFF.md)**

**Correction after Cycle 225, 23 December 2026.** This is the historical review. [X209](results/X/cycle209.md) and [A211](results/A/cycle211.md) have independently confirmed §3's batch advice equivalence and reduced its long witness cost. The parity endpoint in §5 was already achieved in [G62b](results/G/cycle62.md) and audited in [X63a](results/X/cycle63.md). Use the [Cycle 211 decision](DECISION_211.md), [closing assessment](STRATEGIC_ASSESSMENT.md) and [Cycle 226 guide](CYCLE_226_HANDOFF.md) in place of the allocation below.

The fixed-clock result is open. My recommendation is to promote the uniform refuter question and direct PV₁ nonproof to parallel primary investigations. Keep exact-clock repair as a bounded experiment. Its strongest result so far buys a real computational guarantee. Even a complete amplification theorem would still leave the decisive implication missing.

This is a review of [edition 27](RESEARCH_STATUS.md), its [ledger](MASTER_CLAIMS.csv), [proof dependencies](DEPENDENCY_GRAPH.md), [negative findings](COUNTEREXAMPLES.md) and selected parent-repository results. The handoff adopts the research priorities. The paper and ledger remain unchanged. This review makes no priority claim or fresh certification of all proofs. Historical entries retain their original status. The proposed observation below needs independent review.

## 1. What did we set out to prove?

Use the full marked program and the original native v1 conventions. The machine sees only the formula. It can output **any** satisfying assignment, including on its last allowed update, $Q(n)=(n+2)^2$. A refuter sees the program and must produce both a satisfiable formula the machine misses and a verifying assignment. Different answers on one formula count as one missed word.

Under P ≠ NP each fixed table has a genuine error. Otherwise simulating one perfect table and verifying its answer would decide SAT in polynomial time. This establishes standard truth of $L_2$. It also rules out proofs of its negation in the sound theories under consideration. The problem is how one can find the errors **as a function of the table**.

| Level | What would exist | Reason it matters |
|---|---|---|
| A PV₁ proof of $L_2$ | A polynomial-time selector with a PV₁ proof of its universal correctness | Excluding this suffices for the immediate goal. [Z32a](results/Z/cycle32.md), [Z87b](results/Z/cycle87.md) |
| A proof in the true universal FP theory | An externally correct uniform FP selector | Excluding this is NoRef₂. [L1](results/L/logic.md) |
| PB | A polynomial bound on a shortest witnessed error for every table, equivalently an FP/poly selector | One advice string may be chosen separately for each length. [PI-81](proofs/ascent57.md) |
| Many | For each table and unary k, k distinct errors below one polynomial in marked length plus k | A multiplicity guarantee. The converse Many ⇒ PB takes k=1. [D97](results/D/cycle97.md) |

The PV₁ proof gives a uniform selector, which in turn gives PB. The reverse implications are open here. PB ⇒ Many is open. Failure of PB would itself suffice for NoRef₂. Consequently **the difficult case for a direct uniform attack is PB true**. A contradiction derived from the existence of a specific refuter must use something beyond the mere existence of ordinary errors.

## 2. What survived the investigation?

| Work | What we can use | Boundary |
|---|---|---|
| [PI-2](proofs/rigidity.md), [PI-111](proofs/nonlinear87.md), [G88](results/G/cycle88.md) | Equal cuts can conceal different sharing structures. Exact catalytic rigidity holds in the specified equality-tensor setting. Nonlinear recoding can outperform affine protocols. | A tensor lower bound becomes a machine lower bound only after proving that every relevant implementation incurs that cost. |
| [PI-7](proofs/menus.md), [PI-23](proofs/lists.md), [PI-116](proofs/walk92.md), [PI-122](proofs/tags104.md) | There are simultaneous defeats of restricted lists, and geometric tests that reach actual selected challenges. Cheap covering computations can give genuine batches. | R0's implementation premise, access and ordering costs, arbitrary reuse, and the refuter's ability to choose the formula all matter. The required cheap representation has not been forced. |
| [PI-25](results/Z/cycle22.md), [PI-46](proofs/common-failures.md), [PI-47](proofs/negative-caps.md) | Conditional independence in V⁰ for specified trace demands, and unconditional independence for particular mixed or capped statements. | Granting execution changes the proof problem. Negative-only unrestricted $L^-$ over V⁰ remains open. Defeating all the present subquadratic caps leaves arbitrarily large fixed powers untreated. |
| [PI-30](proofs/trace-totality.md), [PI-32](proofs/transfer.md), [PI-89](proofs/induction65.md), [PI-94](proofs/fixed72.md) | The precise fixed-sentence comparison reaches full bounded induction. Proof at any compared level would give proof at PV₁. Nonproof at PV₁ would rule out all of them. | The exact assertion and translations matter. No general collapse of theories, PA or ZFC transfer follows. |
| [PI-54](proofs/total44.md), [PI-64](proofs/aggregation50.md), [PI-71](proofs/parity53.md), [PI-83–84](proofs/collection61.md) | Total correct SAT devices can coexist with missing joint answers inside weak models. There are independence results even when the designated circuits evaluate on every input. | Internal satisfiability, pointwise execution, global evaluation and collection are different requirements. A missing list does not give the single-challenge nonproof. |
| [PI-95](proofs/clocks73.md), [PI-97](proofs/prefix74.md), [PI-104](proofs/windows80.md) | The successful-prefix argument gives a conditional independence result for a formulation standardly equivalent to P ≠ NP. The full-clock version admits precise finite-window tests. | PI-97 reproduces earlier work in the parent repository (`doc/paper/pv1/conditional-independence.tex`). Its nonstandard exponent cannot replace the numeral two. Nonproof of the full variable-clock assertion would not itself imply fixed nonproof. |
| [PI-118](proofs/unknown95.md), [PI-119](proofs/bands97.md), [L99](results/L/cycle99.md) | One call gives a batch or a longer error. In a PV₁ model a bounded error horizon with internally too few errors already yields a perfect table. | Repeated growth breaks a single polynomial horizon. A model omitting a batch may still have new errors arbitrarily far out. Extra EF completion requires extra evidence. |
| [D101](results/D/cycle101.md), [Z113b](results/Z/cycle113.md), [PI-128](proofs/price113.md), [D195](results/D/cycle195.md) | A positive logarithmic clock increment suffices. A sufficiently small first-error bound in state count also works at the original deadline. Quantitative minimizers constrain repair cost. | Arbitrary polynomial degrees remain. Public suffix coding intrinsically costs logarithmic length. Modified oracle examples such as [L130b](results/L/cycle130.md) require different syntax. |
| [PI-163](proofs/alias196.md) through [PI-166](proofs/join206.md), [G203](results/G/cycle203.md) | A refused intervention can cost zero updates. A covered list can be repaired without protected scouting. Common edits, assignment correction and cheap geometric masks sometimes suffice even with no time to spare. | A simultaneously usable cut, funded continuation and correction on the actual misses remain to be forced. The gate obstruction applies to a uniform service on its entire passing class. |
| [L197](results/L/cycle197.md), [Z199](results/Z/cycle199.md) | Under a hypothetical proof, checked fallback can reproduce every externally correct selector on standard inputs. We can also choose a normalized verified selector for which an earlier error gives a polynomial batch. | A normal form gives a target to attack. It does not show the target impossible. An argument about standard replies alone cannot exploit verification in the intended way. |

## 3. What if we were handed PB ⇒ Many tomorrow?

The [initial Cycle 206 recommendation](STRATEGIC_ASSESSMENT.md) was 40% direct logic, 40% actual-list repair and 20% computational geometry. Its risk is that most of the latter two tracks can succeed without explaining why a **uniform** refuter should fail.

### Review observation · Proposed corollary awaiting independent audit

**Many is equivalent to a deterministic FP/poly batch selector** on input a valid table and unary k. This adapts the [PI-81](proofs/ascent57.md) two-case argument. No new native compiler or clock is assumed.

Fix marked length m and k. Under Many choose its fixed polynomial bound. For each valid m-bit table v compile a satisfiable formula asking for k distinct errors of v through that bound. The ordinary bounded SAT encoding of [PI-118](proofs/unknown95.md) checks the k assignments, distinct raw formulas and exact timed failures. Give the query k different tautological endings. Every solution of any version decodes to a batch for v. Each version has polynomial length in m+k.

Make a matrix with the valid m-bit tables as both rows and columns. Row u covers column v if u solves at least one of v's versions at that version's native deadline.

* While one row covers at least half the remaining columns, retain the row and remove those columns. If all are removed, at most m+1 rows suffice as advice. For input v run these rows on its versions, verify and decode.
* If the procedure stalls, sample m+1 remaining columns independently and uniformly. Each fixed row has probability at most $2^{-(m+1)}$ of covering all sampled columns. At most $2^m$ rows exist. Fix a sample for which every row leaves some sampled column uncovered. Store those columns and one satisfying assignment per version as advice. The input table, now viewed as a row, misses **all k** distinct versions of one sampled column. Test and output them with their witnesses.

The simulation and advice are polynomial. Empty valid lengths are vacuous. One advice string per total input length can concatenate all relevant (m,k) entries over the polynomially many splits. Conversely the selector's output length implies Many. As a check, the two matrix alternatives passed exhaustive enumeration of the 66,066 Boolean square matrices of dimensions 1 through 4. This checks only the combinatorial step. No priority claim or use as an established ledger premise is intended.

**Interpretation.** Even if this observation is set aside, Many by definition gives no procedure for choosing the witnesses. The argument explains how advice can supply one. The advice can contain actual assignments. We have no procedure deriving it uniformly from the input length. A proof of PB ⇒ Many would settle a real multiplicity question while leaving open why P ≠ NP should exclude a uniform first selector. Even arbitrary polynomially many uniformly supplied errors still need a further use.

## 4. Priorities for the next round

Use these starting percentages for a time-limited comparison. Reassess after Cycle 211.

| Effort | Question | Result that earns further work |
|---|---|---|
| **35%** | **Use the actual uniform refuter.** Assume one fixed externally correct R, including its code and runtime. Can one turn R into a polynomial SAT solver? | Give a reduction on arbitrary input seeds that uses a feature of how this particular R computes its legal replies, or prove a genuine limit on that reduction. Pay for every restart. |
| **35%** | **Use the PV₁ correctness proof.** Pursue a model via PI-118/119, and independently attack Z87b's verified Extended Frege printer for one candidate at all widths. | Derive a semantic error gap and small internal count in a bare PV₁ model, or a restriction using the correctness derivation that survives checked fallback and proof recoding. |
| **20%** | **Test repair and ATG together.** Use the normalized selector and the actual list. Try a controlled change that repairs the chosen first failure, while preserving previous successes on the full required comparison horizon. | Z199b would then force a new genuine miss or a batch under its conditions. Prove a polynomial bound on the whole sequence of table sizes and comparison horizons. Alternatively, prove that escape from the tested class forces further genuine misses. |
| **10%** | **One independent near-term result.** Target the parity collection endpoint below. | Remove a strict exponent loss or prove why that construction necessarily loses it. Keep the consequence specific to collection. |

### Two tests before extending the work

1. **Give the proposed argument Many for free.** Then give it an FP batch generator, then a PV₁-verified one. At which step does it actually yield a solver for arbitrary SAT, a contradiction with P ≠ NP or a countermodel? If none, the downstream argument has priority over more amplification. A reduction that works for every consistent legal reply faces the certificate argument in [D5-C](results/D/cycle5.md). Under population it would also give NP = coNP. This is a demanding extra consequence, compatible with the stated assumption as far as this project has established.
2. **Check where the extra power is used.** Compare a proof-dependent candidate with the verified fallback of L197. Test the model construction against [L99a,b](results/L/cycle99.md). A missing batch can coexist with a proper successor-closed cut of attainable counts. On the hard seed supplied by P ≠ NP, a cofinal extension can realize many failures, obstructing the desired EF exclusions. Neither fact supplies a perfect table. For the uniform route, [PI-90](proofs/intervals69.md) permits different intervals and different advice lengths for the easy and hard phenomena. An overlap must be proved.

One important quantifier check for the joint experiment is that [PI-166](proofs/join206.md) protects through **b**. The comparison in [Z199b](results/Z/cycle199.md) can use larger auxiliary words. A successful local repair cannot be iterated using that comparison until every queried word lies inside the protected range or a new transfer argument covers it.

## 5. Which different result could be closer?

These are judgments about the remaining proof tasks. A small numerical gap is weak evidence of mathematical feasibility.

* **Best adjacent logical target.** At quadratic gate budget [PI-83](proofs/collection61.md) gives independence for freely chosen $n^a$ answers for every fixed $a>3/4$ in the specified parity setting. Try $u=\lceil n^{3/4}\rceil$. The current storage argument needs $2(1-a)<\gamma<1$ and $a>3/4$. At the endpoint the first interval is still nonempty. The separate obstacle is the binary pivot count. With degree budget D of order n times logarithmic factors and bonus B of order n^(1/4) divided by logarithmic factors, the proof discards order D/B pivots and pays order log n bits per discarded pivot. This does not give the required o(u) loss at the endpoint. Try reducing the discarded count or amortizing its encoding cost. The presence of a $\sqrt n$ example in [PI-91](proofs/local69.md) does not solve this problem because the device grants differ.
* **Strong alternative with a clear change in quantifier.** [PI-54](proofs/total44.md) gives cofinally many correct quadratic gate lengths internally. [PI-56](proofs/intervals46.md) reaches every sufficiently large admissible length at any fixed exponent above two. At two the latter proof would require $d>1,c>2,dc<2$, an impossibility. A new way to cover the intervening lengths is required. These are weak-model statements, with no standard SAT circuit bound inferred.
* **Most sharply delimited standalone geometry problem.** [G88](results/G/cycle88.md) gives the four-site optimum outside one exceptional residue family and a uniform asymptotically vanishing relative gap inside it. One boundary subfamily also has an exact finite formula. Close the remaining finite gap if the aim is a completed ATG theorem. Do not count that as progress on independence without a runtime consequence.
* **Closer in subject matter, farther in proof.** For uncapped negative-only $L^-$ over V⁰ the current cap argument still needs arbitrarily high fixed powers. [PI-47](proofs/negative-caps.md) explains why reaching precisely the square would not suffice. The full-clock all-exponent route under PI-104 is worth reopening if a method attacks every guarded window. The already known prefix argument does not do so.

No direct transfer here reaches ordinary NP versus coNP, unrestricted circuit lower bounds, PA or ZFC. Retain those as separate objectives. The strongest reason to keep the fixed quadratic sentence central is that PI-89 already tells us exactly how far its nonproof would travel.
