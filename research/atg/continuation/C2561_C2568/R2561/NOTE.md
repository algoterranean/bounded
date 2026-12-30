# R2561 — complete kernel proof of accepted original native EF byte checker soundness

## Result

This closes the R2545/R2553 missing loop and raw width joins. The theorem is for the actual original executable Lean ByteArray checker checkEF, unchanged in R2545, not merely its abstract formula-line or factored surrogate. Every successful byte-checker result implies the raw parser succeeded and the actual parsed canonical literal CNF has no satisfying valuation. The proof handles all finite input words accepted by that exact checker, including malformed proof syntax rejection via the original parser. No assumed semantic arena invariant, rule soundness, raw width bound, or decoded-record relation is left as a premise.

Exact final theorem (Lean 4.26.0):

    theorem checkEF_accepted_unsat {raw proof ans}
        (h : checkEF raw proof=some ans) :
        ∃ cs n, parseRaw raw=some (cs,n) ∧
          ∀ v : Nat→Bool, ¬SatCNF v (cs.toList.map Array.toList)

Also original_checkEF_sound exposes the parsed object explicitly.

## Proof

- RawWidth2561: proves exact original parseRaw equality to factored loops using actual token/name/clause/formula parser body and MProd states. All successful literal insertions raise width to maximum of previous width and actual name. Sorting and eraseDups preserve membership in original literal list. Accepted inner and outer loops preserve width bounds; actual_raw_width establishes maxVar of original raw canonical conjunction ≤ actual parsed initial n.
- ByteCore2561: factors original accepted record body into the physical readNat/readLit/manyNat parsers and exact original metadata/extension/inference guards. manyNat_size proves actual counted numeric array length; every accepted inner env loop returns flag none and actual bounded metadata for each substitution ID, and accepted premise loop supplies exact R2553 premStep loop.
- RecordSound2561: branch_sound extracts exact fresh variable checks or rule/environment/premise/output checks and invokes checked R2553 native inference/extension bridge; original proof-input parsed index count equals actual premise pointer array length. recordStep_ok and recordLoop_ok prove inductive Derives and LinesRel invariant throughout all successful factored record iterations.
- OriginalEq2561: proves **exact equality of original R2545 checkEF raw proof and factored byte checker checkFactored raw proof for all byte inputs**. All original early-return MProd states and monadic check continuations are accounted for. The only subtlety is an original inner forIn returning an early answer marker: on a successful inner loop the marker is provably none (envLoop_ok/pairLoop_eq), so restricted successful-bind congruence optBothOn suffices. The actual original and factored accepted computations are thus identical, not just fixture-equivalent.
- FinalSound2561 combines proved actual readArena, original raw width, verified record loop and actual target/terminal R2553 results. OriginalSound2561 rewrites with the exact original-equivalence theorem, deriving original_checkEF_sound and checkEF_accepted_unsat including raw parser success (otherwise checkFactored cannot return some).

## Scope

This is an ambient Lean theorem about the exact standard chosen EF byte grammar (the D2538 p-equivalent fixed ordinary EF system), not a theorem expressed/proved inside bare PV1/S2 or an identification with some unidentified historical EF numbering. Standard true universal-open correctness with the actual raw Val Boolean can follow from literal semantics plus the proven soundness theorem when the actual FP functions are interpreted in U_FP; named object-level representation and standard grammar-to-archived Val equivalence remain separate. No arbitrary PIND source recognizer, BRCP, Oliveira 5.15, or P/NP independence theorem follows by itself.

## Audit and controls

12 printed theorem audits clean, no sorryAx (5 raw width, 3 record loop, 1 full original equivalence, 1 factored soundness, 2 final original-byte soundness). All ordinary Lean axioms propext, Quot.sound, Classical.choice. Older R2553/R2545 imports independently recompiled. Actual concrete 31-bit marked raw contradictory unit pair and 5,323-bit EF proof produced by D2538 ER-to-EF source, includes extension; Lean original and factored checker both accept exactly (70 arena nodes,73 lines,1 extension,1,021 expanded ordinary formula cost) and truncated rejected. R2545 already replayed unchanged original on 38,978,222-bit full artifact; did not repeat costly full native replay this cycle. Control artifacts are exact one-byte-per-bit words, not compressed text proof.

Replay script imports unchanged previous theorem sources into temporary directory, runs all new kernel modules and actual native bit-fixture control. No push/commit.
