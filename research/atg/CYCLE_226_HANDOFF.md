# ATG · Cycle 226 handoff

**Edition 28 · completed through Cycle 225 · 23 December 2026 · branch atg**

## Verify before editing

Use the complete tree or `ATG_Continuation_2026-12-23_v28.zip`. Preserve prior archives and uncommitted work. From `atg/` run

```sh
set -e
git status --short --branch  # In a Git checkout only
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp)
python3 -B verify.py --lean > "$out"
cmp "$out" experiments/verification.txt
```

In an archive without Git omit the Git line. The [revised paper](output/pdf/Geometry_and_Independence.pdf) has 320 pages with §§307–319 added. The [ledger](MASTER_CLAIMS.csv) has 1,395 records. Read [status](RESEARCH_STATUS.md), [decision at 211](DECISION_211.md), [assessment](STRATEGIC_ASSESSMENT.md), [review and correction](STRATEGIC_REVIEW.md), [integrated report](INTEGRATED_REPORT.md), [graph](DEPENDENCY_GRAPH.md), [open problems](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [literature](LITERATURE_REVIEW.md), [log](RESEARCH_LOG.md), [paper source](Geometry_and_Independence.tex) §§1–6 and 295–319 and the relevant proofs below. Provide every role with both full papers, the [research contract](baseline/Track_A/WORK_ORDERS.md), [claim template](baseline/Track_A/CLAIM_TEMPLATE.md), ledger, reports and verification suite.

Retain the [prior work check](CYCLE_207_HANDOFF.md) including the parent `doc/` comparison paths and commit. Search repository and primary literature before claiming novelty. PI-97 is a reproduction. [G62b](results/G/cycle62.md) and [X63a](results/X/cycle63.md) already covered the granted three-quarter collection target. Check that an adjacent theorem affects the original sentence before moving resources there.

## Begin with the stronger proof burden of verification

The immediate goal under P ≠ NP is PV₁ ⊬ L₂. The stronger goal is NoRef₂ under that same assumption. Keep T = universal PV₁, U = all true universal open PV axioms, V = true universal closures of bounded PV formulas. Dec asks for a SAT witness or an Extended Frege refutation, without a size cap. L₂ asks for one witnessed miss per valid table. PB asserts a polynomial bound on its shortest raw length. Many asks for k distinct raw words through one polynomial in marked length plus unary k. The bound, a selector with advice, a uniform algorithm and a verified algorithm have different roles.

Keep the exact [native v1](results/Z/cycle32.md), including all 36 rows per live state, marked fields, original alphabet and heads, hidden work origins, unrestricted positives, any satisfying answer, and emissions through the final update of Q(n)=(n+2)². Charge all interventions explicitly. Our diagnostic work runs externally and gives no free native update.

### H226-LOGIC · 45%

L and Z should independently attack the two branches. A proof in T gives a verified selector. A countermodel in U would already achieve the stronger exclusion. An omitted input in T suffices for the immediate one.

1. Start with [PI-118](proofs/unknown95.md), [PI-119](proofs/bands97.md), [L99a](results/L/cycle99.md), [L104b](results/L/cycle104.md), [L208](results/L/cycle208.md) and [Z219c](results/Z/cycle219.md). Can one obtain an omission **together with** a formula having neither an internal witness nor an internal EF refutation? Use actual finite diagrams under the separation premise. Failure on this branch alone does not establish provability on it.
2. If T+¬Dec proves L₂, test whether one table in a generated T hull can carry the bounded EF exclusions of Z219c simultaneously for every standard exponent. Write each exponent and proof-size cap separately. With PB such a hull must violate a true open universal sentence. No diagram of a substructure of true arithmetic can realize that plan. Do not treat PB as given in the original target. State the alternative if it fails.
3. Compare [PI-89](proofs/induction65.md), [Z87b](results/Z/cycle87.md), [L197](results/L/cycle197.md), [Z199b](results/Z/cycle199.md) and [L217c](results/L/cycle217.md). A failure of verification for one guard or printer cannot exclude a different verified term. Seek an obstruction applying to every candidate or an internal omission.

### H226-UNIFORM · 40%

D and A should take one actual externally correct refuter R, including its code. Use [PI-168](proofs/descent220.md), [D221](results/D/cycle221.md), [PI-170](proofs/activity224.md), [A224](results/A/cycle224.md) and [X225](results/X/cycle225.md).

* Can an arbitrary seed be made recoverable from the actual answer on a certified table, or a trace of R on it? A reduction has to work even when answers vary among legal assignments. Check [D5-C](results/D/cycle5.md), [D207](results/D/cycle207.md), [PI-167](proofs/observations215.md) and [L217b](results/L/cycle217.md) before assuming that indirect source inspection escapes the legal-history test.
* In parallel try to solve the restricted first task itself. A bounded miss or a supplied omitted positive activation on a nonsaturated row suffices in X225b. The bound on the response must be fixed in the table size before constructing the tests. No semantic exhaustion of the lists is known. The opposite direction is important. A general selector for this promise would give an FP refuter, changing the research question.
* Test whether the simultaneous lower replies of D221b eliminate a genuine obstruction to this construction. An inaccessible vertex can expose a local defect. It does not falsify a rule promised only on reachable vertices. Do not reinstate the larger A224b demand in the single-answer reduction.

### Joint tests and adversarial review · 15%

E, G and R should test the two investigations on concrete successful runs. Try to show that transitions with few successful tests can be removed while preserving genuine answers or to exhibit a barrier for such a step. Charge every cost. X should independently audit both tracks, including shared assumptions. Run all eight roles in maximum concurrent waves. Reassign stalled tasks promptly.

**H226-TRANSFER.** Keep standalone amplification paused. Before reopening it, supply the downstream inference missing even under a T-verified batch grant, then explain why a proof of L₂ supplies the required grant. [X209](results/X/cycle209.md), [A211](results/A/cycle211.md) and [PI-169](proofs/portfolio223.md) do not supply these arrows. [E213](results/E/cycle213.md) removes the need for global protection in its conditional pullback. Do not spend a cycle reconstructing it. Work on parity at the square-root scale only with a plan to bridge [X222](results/X/cycle222.md)'s exact and approximate counts.

## Decision and delivery

After five cycles write down which actual assumption was used, what grant the contradiction needs, and which implication was removed. Reallocate accordingly. For each claimed improvement require an independent audit and explicit falsifier. Preserve all historical claims, distinguish conditional arguments and reproductions, update the paper, proofs, records, controls, strategy and next guide. Use `sh build.sh`, run the suite, regenerate the transcript and archive under a fresh name, then compare hashes, a clean rerun and PDF text. Finite controls and scalar Lean lemmas do not verify the central paper proofs.

## Restart prompt

> Resume ATG at Cycle 226 on branch `atg` under the original PI mandate. Read `atg/RESEARCH_STATUS.md` and `atg/CYCLE_226_HANDOFF.md`, follow the reading requirements and verify edition 28 before editing. Activate all eight roles in maximum concurrent waves. Prioritize the bare PV₁ countermodel and verified-proof branches in L208 and Z219c. In parallel attack the actual uniform refuter using PI-168, PI-170 and X225b. Keep P ≠ NP ⇒ NoRef₂ as the stronger goal and P ≠ NP ⇒ PV₁ ⊬ L₂ as the immediate goal at the exact inclusive v1 clock. Require a downstream contradiction before reopening general amplification. Run Cycles 226–235 autonomously, reassess after 230 and continue while progress warrants. Independently audit central claims, preserve earlier work, update all records and verify a fresh continuation package.
