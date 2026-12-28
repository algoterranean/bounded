# ATG Cycle 1124 — Uniform native transcript interface

**Priority:** conditional conventional P versus NP independence over PV₁ or stronger; emphasis on robust SAT windows and removing the extra finite-interface premise in C1123.

## Result (scope exact)

We rebuilt the original, pinned `PaperI.lean` (public bounded repository, commit a43302e52ce6fe3a8eaac525bddbfa85df1fcf55, SHA256 dfee3981b703981f7b74d7ccd23a119ab66e36dff630273e7eb3b5044833eb55), rather than using a toy machine or an assumed checker. `UniformNative1124.lean` imports it directly. It provides 32 theorems on arbitrary input machine words, with both legal and malformed tables, genuine 2-work-tape search and 5-work-tape decision, and exact native bit-packed transcripts. Every proof is on standard Lean Nat and lists. This is **not** yet an object-level proof in PV₁, a Lean model of T₂, or an independence proof without further assumptions.

### 1. Exact joint variable-code trace producer (F_s)

Write E for the *input* marked machine word, F for raw CNF bits, T for the supplied horizon. Let M=traceMachine(k,E), q=codeQ(M). Our output is one explicitly defined function

    rows(k,E,F,T) = makeChain(step(k,M,F), initial(k,M,T), T)
    packed(k,E,F,T) = packTrace(k,q,|F|,T, rankRows(q), map(encodeWire(k,q,|F|,T), rows))

For every E, F, T, and either native kind, `checkPackedTrace k E (mark F) T packed = true`. This is a genuine universal implementation theorem, not the previous per-fixed-source existence theorem. If E is invalid, the usable header is preserved (or q=1 dummy) and all T+1 rows are exactly the initial rejecting configuration, with empty output. Malformed input CNF handling belongs to the separately defined SAT verifier; the transcript is generated even on malformed raw input. Unmarked input to the checker is rejected by the checker; our builder passes the actual mark.

The rectangle is decoded exactly, and its decoded chronological configurations are uniquely the generated rows. Bounds:

    |packed| ≤ 21 (|E| + |mark F| + T + 4)^2.
    T = (|F|+2)^s  =>  fixedPacked_s has polynomial length jointly in E,F for each fixed s.
    |lastOutput| ≤ T.

The actual acceptance condition includes the terminal state q, not merely a satisfying output. For any fixed deterministic verifier V, define success as legal code AND the exact final state equals q AND V(F,lastOutput)=true. Thus an actual witness a with V(F,a)=true and success=false produces the full packed failure trace in polynomial size. This version includes the case where the search code wrote a correct assignment but failed to enter the accepting configuration. If success holds for every input with a represented valid assignment, the same success predicate decides the verifier's existential search language in the standard semantic setting.

Runtime argument (ordinary mathematics, not a verified resource counter): header and row parsing use polynomial scans in |E|. Each configuration contains two or five tapes of T+1 trits, input and state/head indices, and at most T bits of output. Each of T transitions requires only indexing the supplied table, reading input and fixed-count tape cells, changing fixed-count cells, and appending at most one output bit. The ranks and rectangle are built by bounded scans. All data and iteration lengths are polynomial in |E|+|F|+T; the exponent is independent of q (no code-dependent outer degree is needed). Setting T to a fixed polynomial of |F| makes the single builder polynomial time jointly in E,F.

**Remaining part of F_s:** formalize the producer and recurrence in intrinsic binary PV function symbols with a fixed *syntactic* polynomial length cap; prove the object-calculus formula connecting its exact rank, trace, pair witness and success flag to the literal `OriginalLower` matrix in arbitrary PV₁ models. The existing `PaperIHardStandardTruth.standard_legal_witness` and `standard_invalid_witness` prove the standard semantic versions, including the latter's empty-CNF/empty-assignment case. Those object proofs cannot be inferred from the standard Nat theorem.

## 2. First-terminal and clock-record component of W_s

For any legal variable decision code and any generated history through T that contains a terminal configuration, the explicit `terminalTime` is the first index found by scanning for state≥q. It is positive and ≤T; all earlier states are live and the final state is exactly q or q+1. Cropping the unused suffix of every work tape gives a checked trace at that *exact elapsed time*, equal to the recomputed history at that time. The explicit capped multiplication clock generates the actual one-hot rectangle at observed elapsed time τ, with `(d+1)(τ+1)+1` bits; it is accepted whenever τ≤(|F|+2)^d. No huge value (|F|+2)^d has to be materialized in the clock generator.

This establishes exact first-terminal readback, history generation and clock synthesis for W_s **given** a valid terminating decision machine. It does not yet generate the decision wrapper A_s(E) for a variable E or prove its deadline and semantic invariant inside PV₁. Crucially, the capped clock generator depends on actual τ and unary-measured d, not on computing an exponential clock.

## 3. Connection to the conditional-independence objective

C1121 robust-window theorem and C1122 advice-spectrum theorem are unaffected. C1123 reduced the bridge to a finite interface E_s consisting of F_s, N (the feasible Cook–Levin/native CNF adapter), and W_s. If P≠NP and PV₁+E_s does not prove L_s, then the perfect-search model collapses bounded formulas to open formulas, upgrades to T₂ and realizes the conventional P=NP statement. Standard truth gives the opposite model. These are statements about model construction in the metatheory, not claims of a new proof of P≠NP.

C1124 removes the ambiguity over whether the *literal native record constructor* can be uniform in variable code at fixed degree: there is now an actual explicit function with exact standard kernel-checked semantics. To remove E_s we must show these universal correctness equations are *provable in the object theory*, not simply true. No new unconditional independence result is claimed.

## 4. Next highest-value step

Target the actual bounded-recursion-on-notation term and object induction for F_s, not more abstract equivalent formulations. Existing source route: `BinaryPVRecursion1070.recProgram`, `recProgram_exact`, `rec_rep`; `PaperIISourceNativeRecStep.boundedStep_uniform`, `PaperIISourceUniformMatrix.matrix_uniform`. The earlier `PaperIIDynamicConfigIndexFull.actualRowAt_native` builds uniform variable-code **decision** rows using `PaperIIDynamicStepEmitExact.emit_exact` and guarded iteration; `PaperIIDynamicTraceAssemblyExact.full_exact` then packs them. Generalize those exact physical routines to search output, or use the direct trace producer and PV bounded recursion. The existing WRep theorems are standard representability/closure, not themselves proofs in PV₁. For the decision wrapper, one useful concrete design is to hardwire a variable search code into a fixed universal bounded simulator, then verify actual output, with explicit degree bound and serialized code length. The wrapper is separate from the first-terminal construction checked today.

If bridging to object proofs requires a new huge formalization infrastructure, document the precise remaining proof obligations and avoid claiming incremental new independence results. Revisit robustness directly through a meaningful new weakening or independent complexity premise rather than proliferating near-identical certificates.

## Reproduction

Lean 4.26.0. The pinned PaperI source is included. Run:

    lean -o PaperI.olean PaperI.lean
    LEAN_PATH=. lean -o UniformNative1124.olean UniformNative1124.lean
    LEAN_PATH=. lean Controls1124.lean

The full public repository and Mathlib are not required for this isolated check. The upstream PaperI module and our new proofs were compiled with Lean 4.26.0. The printed axiom audit contains only propext, Classical.choice, Quot.sound. No sorryAx.

Source: https://github.com/algoterranean/bounded/blob/a43302e52ce6fe3a8eaac525bddbfa85df1fcf55/research/atg/formalization/PaperI.lean

Controls: 138/138 trace checks (legal variable search codes and malformed search/decision words, several horizons), 2/2 legal first-terminal decision checks, 630/630 capped-clock checks (both acceptance and rejection). Total 770/770. The legal decision controls compile real 972-row tables, not abstract transition functions. These finite controls supplement, not replace, universal Lean proof.
