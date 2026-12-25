# D600 · Actual marked W_run ground fragment and native proof-authentication boundary

Cycle 600, D. Endpoint-directed follow-up to [D592](cycle592.md) and [STRATEGIC RESET](../../STRATEGIC_RESET_594.md), coordinated with R598, E597, L596, Z601 and root. No new arbitrary source geometry or alternative lower-bound predicate. The literal original marked native machine and verifier remain fixed: valid tables all 36 rows/state, original input sentinels/true work origins, inclusive Q(n)=(n+2)^2, terminal row includes writes/moves/append, halted row freezes entire configuration, arbitrary genuinely verifying output, no output readback. The deliverable is an explicit ground manifest fragment with **conditional paper-derived** native provenance, not an authenticated full universal PV presentation.

## 1. Exact original marked definitions and what is already established in paper

Read [L22](../L/cycle22.md), encoding steps 1–4, and [Z32a](../Z/cycle32.md), especially “The machine and the last internal step.” Z32a fixes low-end bit index marking

    mark(w) = 2^|w| + Σ_(i<|w|) w_i 2^i.

Tape order is low-end-first in the numeric representation; within addressed destination/field bits the native serialization remains big-endian. Program 0 invalid, marker 1 the empty raw word. Good y is marker plus actual raw pair 1^n 0 F a with exact n raw F bits and exact verifying dense answer a. In particular y=2=mark('0') is the empty conjunction/empty answer, genuinely Good. Invalid table starts halted reject.

L22's full trace includes width certificate, actual 36 rows/state validation, exact states and both work arrays/heads through t, entire input head range including sentinels, actual append lengths/bits, actual initial and each successive row, terminal freeze, and the final allowed row. No partial subsequence, local chart or verifier oracle replaces it.

Z32a uses sharply bounded tests G(y), P_T(e,y,z), D(e,y,z) (Good, full Trace and Succ). G/P/D can be compiled as explicit guarded bounded OR/AND folds by limited recursion on notation, and Run(e,y) by accumulating the original chronological row array with a smash-bounded clock, then scattering into L22's fixed paired fields. The paper proves in S1_2(PV) the row-prefix invariants by length induction, including numeric head/output bound by elapsed time, static width certificate and determinism. By the stated Buss conservation theorem it obtains bare universal conclusions:

    P_T(e,y,Run(e,y)).
    P_T(e,y,z) → (D(e,y,z) ↔ D(e,y,Run(e,y))).

The closed Boolean definition in that representation is

    W_run(e,y) = G(y) ∧ ¬D(e,y,Run(e,y)).

One must retain **this particular verified Run/Trace/Succ** computation; a new symbol with standard extensionally equal Python behavior has not thereby acquired a bare PV definition or proof. The manifest's common names are Good, Trace (arity3 full trace), Succ, Run, Wrun, Valid, as coordinated with R598/E597. The physical Python reference below computes direct W on actual table/pair bytes; it does not implement/authenticate the Z32a entire packed trace proof.

The machine-formalization blocker is precise: the repository has the paper Cobham/length-induction construction schedule and its universal theorems, not an actual numbered Cobham definition/limited-recursion data object for each of G,Valid,P_T,D,Run,W_run in the newly selected L596 numeric PV signature, nor a machine-checkable bare derivation of that compiler's exact equivalence to Z32a. Although Z32a's argument supplies mathematical paper provenance (including the stated conservative descent), manifest function spelling alone does not instantiate an authenticated PV definition. Lean [Trace.lean](../../proofs/Trace.lean) proves an abstract equivalence under supplied totality/determinism, not this specific arithmetic compiler. We therefore mark all native-function ground records conditional; do not place them among an independently machine-authenticated recursive axiom enumeration by fiat.

## 2. Actual R598 chosen unit and a genuine first-row opposition theorem

R598 defines T598(c) using the first legal native start row's append high bit. For a valid marked e=c with q-state header 1^q0 and w=|q+1|, the very first row is the scan tuple (state0,input left sentinel0,work blank0,work blank0), at offset q+1. After w destination bits, the six two-bit fields contain the two writes, three moves and final append code. Therefore the high append bit is at q+1+w+10; low bit one later, in actual original raw bit order. R598's Bit598 mark accessor, Qprefix598 and FirstAppendHi598/Lo598 implement these indices. Legal table syntax excludes 11 in **every** two-bit field, including this one.

The two ordinary native candidate raw formulas and marked checking pairs are:

    F_+ = 000010100101001     (one positive unit x1, witness 1)
    F_- = 000011100101001     (one negative unit ¬x1, witness 0)

Both raw widths are 15 and each genuinely requires answer length one. Their marked pairs are respectively numeric 7689240575 and 5543854079, using the original marker convention. T598(c) chooses the negative unit if Hi(c)=1, positive otherwise. Under the R598 exact bit/candidate definitions both possible pairs are Good.

**Native theorem.**

    Valid(c) ∧ (Hi(c)=1 ∨ Lo(c)=1) → Wrun(c,T598(c)).

Proof: Valid excludes hi=lo=1. The actual first old row is selected at initial left sentinel and genuine work blanks, whatever the formula. If hi=1, legal append is 10, emitting actual bit 1, but T598(c) selects F_- requiring the sole answer bit 0. If hi=0 and lo=1, legal append is 01, emitting actual bit 0, but T598(c) selects F_+ requiring sole answer bit 1. An appended first bit cannot be changed. If the final old emitted length is not one, verification also fails. No later accepting behavior, other native work profiles, transition choices or time before the true inclusive T=289 can make such an output verifying. Even if the initial row is terminal, its own append occurs and subsequently freezes. Good remains true, hence Wrun true from the exact Z32a definition.

For bare paper PV provenance, use Z32a's full verified Run row invariant, instantiate the first row and last-row output verifier; length induction in S1_2(PV) yields persistence of the first append through all actual rows, with the halted-copy clause. For this particular candidate the two formula widths are constant and T=289, so even the induction can be replaced by a fixed finite unroll of 289 persistence implications. The final verification is the genuine one-unit parser/exact-length rule. Universal descent applies as in Z32a. This is finite and actual source-specific, not an independent W oracle. R598's exact Cobham symbol IDs/derivations still need authentication to accept these as machine-checked ground instances.

The actual negative type clause ¬Wrun(c,T598(c)) together with Valid(c) therefore forces **both initial append bits zero** (using the bit range clause). This is a real c-dependent restriction, not a constant false/malformed-pair placeholder. It does not constrain all later native rows or imply every actual ground stage satisfiable.

## 3. Concrete conditional ground records

[Manifest fragment](../../experiments/ground_stage/d600_native_fragment.json) and [generator/reference](../../experiments/ground_stage/d600_native.py) use E597's stable AST schema, with L596's numeric 0,S convention and R598's common symbols. Nine explicit records, no duplicate Valid type:
- Valid initial append field legality.
- The two exact opposition-to-Succ implications.
- Summary native Wrun opposition implication above.
- Genuine Good(2).
- Full Trace(c,2,Run(c,2)) at original empty raw width n=0 and T=4.
- Fixed Wrun(c,2) definition using Good and Succ/Run.
- Invalid table implies nonsuccess on the empty pair.
- Separate actual direct-term no-witness obligation ¬Wrun(c,2) (the legitimate fixed unary term t(c)=2), explicitly kind type_exclusion, not a universal PV axiom.

All have source citations and conditional status as specified. R598 supplies the corresponding actual T598 term and checked bit/candidate structure manifest, as well as its distinct type exclusion ¬Wrun(c,T598(c)). The two exclusions may coexist in an actual finite stage. Since the native definitions and derivation are not machine authenticated, any stage SAT/UNSAT result with these records is conditional on the stated symbol/axiom authentication, not an unconditional PV theorem. A successful process check does not prove completeness of the stage enumeration.

## 4. Actual finite standard reference and its narrow meaning

The reference script imports the original v1 check implementation [checks.py](../../baseline/Track_A/checks.py) and tests the theorem across every legal 7-component first row (destination plus six action fields), 3^7=2187 choices at q=1, with all other rows genuinely legal accepting rows. It extracts both actual start append bits from the marker, verifies T598 selects the correct actual marked unit and checks that every case with nonzero first append gives a genuine original W pair. These are finite controls; the universal mathematical reason is the append invariant and exact one-unit verifier above.

It also builds an actual valid q=2 raw table (length 1011 bits) which satisfies **both** actual direct-term exclusions used here: initial left-sentinel row emits nothing, a real empty input reaches right sentinel and accepts after two updates with empty output; on nonempty input transition into second state and scan right, accepting at true right sentinel with output 1. Its first append bits are 00, so T598 selects positive F_+, which it genuinely verifies at update17≤289. This is an actual standard witness for the finite selected two-term fragment, not proof of all-stage consistency, not a standard satisfying assignment to every future no-witness term, and not a refutation of the PI195 semantic barrier. The reference uses original direct native run and V, not the not-yet-machine-authenticated packed trace compiler; no full universal proof checker is claimed.

Both native trace definitions and first-row theorem are genuinely targeted at the original endpoint and can be supplied as explicit paper-derived manifest provenance. Next needed step is an authenticated Cobham definition/derivation for the exact verifier (or a fully proved equivalent explicit compiler) in L596's chosen universal presentation, followed by actual nested stage generation. Even with that done, P≠NP⇒all genuine finite stages SAT remains the missing main theorem; a finite SAT certificate is only pipeline validation.
