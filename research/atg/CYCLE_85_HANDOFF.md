# ATG · Cycle 85 handoff

**Revised edition 16 handoff · completed through Cycle 84 · 22 December 2026 · branch atg**

## Before editing

Check the branch and working tree. Use the revised tree or `ATG_Continuation_2026-12-22_v16_handoff.zip`. The original `_v16.zip` preserves the previous priorities. This revision changes the research agenda only. The [paper](output/pdf/Geometry_and_Independence.pdf) has 162 pages. The first 620 of 679 ledger entries belong to the prior editions. Run from `atg/` in the copy you plan to use.

```sh
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp)
python3 -B verify.py --lean > "$out" && cmp "$out" experiments/verification.txt
```

Read [status](RESEARCH_STATUS.md), [integrated report](INTEGRATED_REPORT.md), [paper](Geometry_and_Independence.tex) §§130–161, [ledger](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [open problems](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [literature](LITERATURE_REVIEW.md) and [log](RESEARCH_LOG.md). Give every role the [contract](baseline/Track_A/WORK_ORDERS.md), [template](baseline/Track_A/CLAIM_TEMPLATE.md), complete papers, proof records, reports and verification tools.

## Prior work check

Search across the repository before committing a cycle to a candidate theorem. Start with `doc/RESULT.md`, `doc/PROVED-RESULTS.md`, `doc/plan/tensor_pv1/00_PLAN.md` and `doc/paper/pv1/README.md`. These paths are relative to the project root. The ATG archive contains the ATG records only. The older material is in the parent repository at commit `1e3b25b0`. If only the archive is available, continue the mathematics and mark repository comparison pending.

| Topic | Read in the parent repository | Compare explicitly |
|---|---|---|
| Fixed clocks | `doc/plan/pv1_fixed_clock_speedup.md`, `doc/paper/pv1_fixed_search.tex` | Separate a named solver, an external family of fixed-clock assertions and one sentence quantifying over all programs at exponent two. |
| Proof complexity | `doc/plan/tensor_pv1/84_CONSERVATION.md`, `doc/plan/tensor_pv1/298_LENGTH_FILTER.md`, `doc/paper/pv1/successful-sat-traces.tex`, `doc/paper/pv1/shortest-ef-refutations.tex` | Check the conserved formula class, proof syntax, proof length, uniform construction and who verifies the generator. These are comparison points. Their applicability to PI-99 must be proved. |
| Replay and clocks | `doc/plan/pv1_adaptive_replay_obstruction.md`, `doc/plan/tensor_pv1/01_TARGETS.md`, `doc/plan/tensor_pv1/05_STRATEGIES.md`, `doc/paper/pv1/conditional-independence.tex` | Read Paper 5, especially Theorem 1 and the padding comparison. Identify which party supplies the record, when the run ends, and whether the program is fixed. |

**PI-97 is an independent reproduction in the v1 presentation.** The December 14 note already gives universal replay and the unary-generated model. Paper 5 records the conditional independence argument. The earlier presentation uses degree 1+ℓ(m) and an explicit history to first halt. ATG uses binary k and a supplied successful prefix. In both models a nonstandard degree absorbs a separate polynomial for each generator. The program produces genuine answers. This leaves fixed L₂ open. Do not count another proof with that same mechanism as progress on the fixed clock.

Each report should name its closest earlier argument, give its exact quantifiers and hypotheses, and state what changes mathematically. Compare the source proofs and relevant external literature before claiming novelty. Mark reproductions, substantive extensions, failed transfers and unresolved comparisons separately. Reassign duplicated work to the first unproved step.

## Two co-primary research directions

**Can a correctness proof force an information-sharing pattern that an unrestricted algorithm can avoid?** Start here. The original arithmetic tensor geometry (ATG) results distinguish representations with identical numerical data. The fixed-clock proof comparisons, including PI-108, currently have no demonstrated dependence on that geometry. Seek a theorem connecting them or a precise counterexample. Keep direct PV₁ nonproof active independently.

| Approximate share of research effort | First deliverable |
|---|---|
| 30% · ATG foundations and computational realization | A transformation rule for a proposed invariant and a cost comparison with actual execution, or an implementation defeating it. |
| 25% · ATG applied to proof complexity | A construction on the actual PI-108 family with a proved composition or reuse bound, or a minimal failure. |
| 25% · Direct PV₁ independence | An argument using the correctness derivation or a countermodel at the fixed exponent. |
| 10% · Geometric witness recovery | A uniform decoder for the satisfying relation with all access and execution costs charged, or a concrete obstruction. |
| 10% · Adversarial review | Independent reconstruction, a cheaper implementation or a counterexample to a proposed transfer. |

Use these as effort targets across waves. Reallocate when a test succeeds or fails. Every central result still needs independent review.

### ATG and proof complexity

**Recover the original objects.** Begin with the supplied paper pp. 6–8, [G4](results/G/geometry.md) and [PI-2](proofs/rigidity.md). Compare [PI-11](proofs/approximation.md), [PI-12](proofs/tiles.md), [G12](results/G/cycle12.md), [PI-15](proofs/interpolation.md) and [E7](results/E/cycle7.md). Record the field, sites, allowed maps, copies, auxiliary resources, normalization and error. Equal-copy catalytic rigidity, nonnegative degeneration and normalized channels have different hypotheses. State which theorem applies and prove that the proposed representation meets its hypotheses.

**First experiment.** Use the actual seeded implication C(i,m(q),h) from [A79b](results/A/cycle79.md) and the certificate (q,i,h,π) of [PI-108](proofs/certificates84.md). Fix h before the program. Keep the program and deterministic graph tapes free. Compare two proofs of the same implication, one reusing a derived lemma and one duplicating it. Specify what each tensor index represents. Test substitution, composition, contraction, fresh extension names and a change in the proof encoding. A quantity that grows merely by unfolding a shared proof into a tree cannot lower-bound the original proof cost.

**First proof obligation.** Derive a bound on the invariant from the cost of every allowed realization and an independent lower bound on the required value, or compile small value into a uniform algorithm. Charge construction, preprocessing, data access, caching, adaptive reuse and recomputation. Compare with an alternative implementation that never materializes the proposed labels. Identify exactly which PI-108 condition would be affected. A bound on one chosen representation, proof system or refuter needs an explicit transfer before it can exclude a bare proof.

**Recovery.** Model the entire relation of satisfying answers. Test whether extensive sharing yields a decoder while limited sharing forces a cumulative cost despite reuse. Specify how answers or descriptions are obtained. Test the word chosen by the actual refuter, any verifying output and arbitrary polynomial exponents. Use [G32](results/G/cycle32.md) and its direct-solver counterexample as a control. H85-REPAIR below gives a second concrete test.

### H85-BARE · direct fixed quadratic nonproof

Seek P ≠ NP ⇒ PV₁ ⊬ L₂ for [ordinary v1](results/Z/cycle32.md). Preserve the whole program as input, unbounded choice of challenge, any satisfying answer and the inclusive (n+2)² clock. Standard truth follows under P ≠ NP. Nonproof remains the hard direction. [PI-89](proofs/induction65.md) applies to this sentence with the same premises. [PI-94](proofs/fixed72.md) treats each fixed k separately.

Start with [PI-99](proofs/catalogue75.md), [X78](results/X/cycle78.md), [A79](results/A/cycle79.md), [PI-108](proofs/certificates84.md) and [A84](results/A/cycle84.md). One candidate for a direct attack is to start with a T₂(PV) derivation of cofinal proof availability for a fixed provably sound system and force an actual semantic error or a fast SAT algorithm. An alternative is a model with one perfect table at the numeral 2. In that model every sufficiently large represented state count must lack an internal certificate, even a long one. Check every candidate and representation. Explain what the proof contributes beyond an FP algorithm.

The PI-108 forward custom rule already has the correctness derivation as an input to its mathematical justification. It cannot serve as an independent source of soundness. Uniform ePK production alone corresponds to T+TT. A lower bound against all generators is sufficient for bare nonproof but can be much stronger. Establish an implication with a new proof technique or exhibit a precise obstruction. A relabeling of the four rows is insufficient.

### H85-REPAIR · arithmetic use of a refuter

Keep P ≠ NP ⇒ NoRef₂ as the ultimate goal. Read [L78](results/L/cycle78.md), [PI-103](proofs/density79.md), [D79](results/D/cycle79.md), [X81](results/X/cycle81.md), [G80](results/G/cycle80.md), [PI-107](proofs/intervals82.md) and [D83](results/D/cycle83.md). D admits a universal challenge to each answer. J_dense requires an FP check without that quantifier. Test an efficient online correction strategy for the particular advice arising in an actual derivation, or a reduction of SAT to correctness of that derivation. Preserve arbitrary reuse. Tag any extra hardness or derandomization hypothesis. A derivation of some successful seed can already have deterministic consequences.

On the recovery side compare [R73](results/R/cycle73.md), [R79](results/R/cycle79.md), [E80](results/E/cycle80.md) and [R82](results/R/cycle82.md). Seek coverage of a selected pair beyond the 10.5 M² range without assuming short outputs. Account for the prefix, data access, simulation loss and the actual answer. Additional decimal improvements alone are low priority.

## Secondary questions

Return to these when a finding bears on the two primary directions or a role has spare capacity.

### H85-FULL · separate full-clock test

Use [PI-95](proofs/clocks73.md), [PI-96](proofs/dialogue73.md), [Z78](results/Z/cycle78.md), [PI-104](proofs/windows80.md), [PI-105](proofs/advice80.md), [Z81](results/Z/cycle81.md), [PI-106](proofs/growth81.md) and [L83](results/L/cycle83.md). Test the one-window requirement for arbitrary fixed j or build a countermodel preserving every exact deadline. A standard polynomial-height model cannot host a nonstandard full exponent. Replacing it with the cuts of Z78a presupposes a solver. No SAT upper bound used in PI-106 follows here from P ≠ NP. Nonproof of L* would leave L₂ undecided.

### H85-DEVICE · parallel circuit audit

Review [G82b](results/G/cycle82.md) before use. [G80a](results/G/cycle80.md) rules out a particular estimate. Try a different rank bound or representation for exactly n² gates and ceil(√n) submissions with internal correctness, conditional installation and individual full vectors. Track simultaneous decision, witness and full-vector collection separately.

## Assignments and review

| Role | First task |
|---|---|
| G | Define the tensor representation and admissible maps. Test PI-2 and the four-site examples under changes of representation. |
| A | Build the PI-108 certificate example, comparing shared derivations, duplication and uniform proof production. |
| L | Pursue the independent direct nonproof. Test internal cofinality and provable soundness in a perfect-table model. |
| E | Translate the proposed geometry into native execution costs. Seek an implementation that bypasses the presumed sharing pattern. |
| X | Attack both tracks independently, including proof recoding, extension variables, arbitrary reuse and nonstandard lengths. |
| R | Seek an any-answer decoder on an actual selected formula. Account for retrieval, preprocessing and every native update. |
| D | Attempt a deterministic SAT algorithm from a certified refuter under P ≠ NP alone. Isolate any stronger premise. |
| Z | Check transfers between proof systems and bounded theories. Test whether an obstruction survives PI-108's custom checker. |

With four slots start G, A and L alongside the PI. Fill each vacancy immediately with the remaining roles, bringing E and X into the first reviews. Use all available slots if capacity differs. The PI should work out the shared-lemma example independently and ask L and Z exactly which quantitative consequence would contradict the proof criterion. Keep a direct fixed-clock attempt running even if the tensor construction fails.

After the first wave, exchange the proposed maps and derivations. Have E and X look for cheaper realizations and R test an actual response. In subsequent cycles either prove the missing transfer, narrow the claim to its justified setting or record the smallest counterexample and change tactics. Report the exact contribution of ATG to each argument. Classify a geometric analogy without a proved implication as an open question.

Preserve old rows and records. Assign fresh IDs and update the paper, reports, ledger, graph, counterexamples, literature, log and handoff. Use a fresh archive name, verify the manifest, reproduce the Lean-enabled transcript in a clean extraction, rebuild and inspect the paper.

### Restart prompt

> Resume ATG at Cycle 85 on branch `atg` under the original PI mandate. Read `atg/RESEARCH_STATUS.md` and `atg/CYCLE_85_HANDOFF.md`. Verify the revised edition 16 handoff before editing. Activate all eight roles at maximum concurrency in waves.
>
> Make arithmetic tensor geometry and direct PV₁ independence co-primary. Start with PI-108’s proof certificates. Test whether a tensor invariant survives proof composition, shared lemmas, recoding and computational reuse, and whether it yields a genuine cost bound or an efficient decoder for any satisfying answer on the actual selected challenge.
>
> Independently pursue P ≠ NP ⇒ PV₁ ⊬ L₂ at the fixed inclusive quadratic v1 clock. Keep P ≠ NP ⇒ NoRef₂ as the stronger objective.
>
> Run multiple cycles autonomously. Seek counterexamples, reassign stalled work and independently review central claims. Treat PI-97 as a reproduction, check repository and literature precedents, preserve prior results, update the records and verify a fresh continuation package.
