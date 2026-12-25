# Lean formalization of the three ATG Rev941 papers
**Scope:** Patrick Sullivan requested this work on Dec 24, 2026: formalize the statements and conclusions of the first three private research manuscripts. This directory is a new, separate formalization effort; it does not overwrite manuscript text or the historical repository's formal/paper4 and formal/paper5 projects. The source documents are `../manuscripts/PAPER_I_Trace_Independence_Rev941.tex`, `PAPER_II_Conditional_SAT_Independence_Rev941.tex`, and `PAPER_III_Trace_Resource_Hierarchies_Rev941.tex`.

## What counts as formalized
1. **KERNEL-PROVED**: a precise declaration whose proof Lean checks and whose `#print axioms` lists only allowed Lean foundations (not `sorryAx`, custom unproved propositions, or admitted declarations). A proof of a mathematical kernel may employ explicitly quantified assumptions as ordinary arguments; it is not the entire manuscript theorem if representation/instantiation remains.
2. **STATEMENT/INTERFACE**: a precise proposition, definition or structured obligation (without a fabricated proof), awaiting the actual mathematical and encoding construction.
3. **UNFORMALIZED**: unresolved native syntax, theory axioms, model, circuit lower bound, compactness, complexity or equivalence. The ledger maps each paper's exact theorem label into these categories.
4. **Full paper theorem** only after its exact formula, native encodings, theory proof or model construction, all hypotheses and conclusion correspond and are checked. In particular ordinary Nat trace proofs do not establish trace availability in a weak arithmetic model; semantic truth descent does not itself prove that a particular hull is a model.

The paper-I/II/III files contain actual first-pass reproducible proofs of mathematical kernels and definitions, with per-paper status ledgers and independent `REVIEW.md`. The two-sorted scaffold supplies literal syntax, evaluation, and the bounded-matrix absoluteness theorem for a genuine initial embedding as an explicit parameter, not a constructed nonstandard model. See `TWO_SORTED_STATUS.md`. The baseline historical code contains explicit axiomatized metatheory; these new files intentionally avoid importing those as if verified results. The old project remains untouched.

## Reproduce
Use the exact existing project pin Lean 4.26.0. See `TOOLCHAIN.md` and `install-lean426.sh`. In a configured environment run:
```sh
./verify_firstpass.sh
```
The script compiles each source independently with core/Std and prints the recorded Lean proof dependencies; it is not a proof of manuscript correspondences by itself. See each status file and the independent review for the actual mathematical boundary.

## Next highest-return verification milestones
- Encode actual marked raw CNFs and assignment checking, native search/decision table headers (36/972 scan rows), exact transition/frozen halts, supplied static binary rank/one-hot chronological traces, clock rectangles; prove executable checkers equivalent to semantic trace with explicit length bounds and pure bounded-language interpretation.
- Formalize two-sorted V0 and selected natural modular theories with literal formulas, axiom schemas, proof calculus, proof soundness, and syntactic old-language statements. Generic preservation scaffold already checked; build actual initial substructure and named FP/weak circuit hulls. Use official pinned Mathlib's existing first-order compactness/ultraproduct results in isolated dependency project if practical, not a new unproved axiom or vague model assumption.
- Prove real bounded-prefix CNF compilation and both witness maps, including table width and guards; formalize missing-prefix/circuit lower and Smolensky-style field characteristic proof or explicitly reference theorem dependency until fully mechanized. Paper I: actual grammar/CYK and DFA encodings with genuine cut and exact reversals.
- Paper II: make native enumerable FP program and local compatibility check concrete; prove genuine ultrafilter/finite-context model and reduction witness preservation; prove precise conditional PCM/anchor criterion and representation.
- Paper III: prove same-scale modular composition with actual compiler, precise strict prime paths, joint omissions, theorem-set deductive meet and effective compact spectra (not only abstract ideal/order statements). 
- Focused research results after Rev941 (L1014/E1013 and subsequent) remain distinct, and should not be silently treated as claims in the three original papers.

External proof review and literature priority are not replaced by the present Lean effort.

## Pass 2 (Cycle 1016–1018)

The second pass adds executable marked native table/trace and raw SAT parser/verifier proofs, concrete modular scanner/CRT proofs, and genuine Mathlib model construction. The arithmetic language L=(0,1,+,×,≤), standard N model, free-ultrafilter ultrapower, diagonal elementary embedding, explicit infinite element and proper +/×-closed polynomial initial substructure are constructed, not assumed. A true two-sorted quotient of finite Boolean lists, actual membership and length, bounded-formula Łoś and exact raw-list comprehension pass in the polynomial cut. **Raw marked words are not yet the canonical V0 finite-set strings**; trailing-zero trimming/extensionality and literal CN theory axioms still require dedicated proof. Named-hull absoluteness is separately proved under explicit correct selector and closure premises; it is not an assumption-free construction of the intended weak hull.

Use `./verify_secondpass.sh` (after pinned toolchain and targeted Mathlib cache setup) to reproduce the expanded modules. Core and Mathlib imports are built in a fresh temporary dependency directory; no source .oleans are shipped. The per-paper and shared-model status notes record exactly which original theorem obligations have been discharged. See `REVIEW_NEXT.md` for independent review. The separate `BilinearPath.lean` and `UniqueCoverIdeal.lean` support new research after Rev941, not those manuscript proofs.

## Pass 3 (Cycles 1019–1021)

A genuine canonical nonstandard Cook–Nguyen V0 model now exists in checked Lean: all literal 15 2-BASIC formulas and the entire shared bounded-number comprehension scheme. TwoSortedProof/V0Syntax/CanonicalV0Proof provide actual classical derivations, soundness, finite support, and satisfaction/countermodel nonproof for the stated old-language axiom set. CanonicalStrings models true finite-set lengths, membership, last-bit and extensionality; BoundedCanonicalTransfer proves actual transfer of term-bounded standard output relations to that initial cut. PowerCut demonstrates an actual standard-true power-table statement omitted in the actual model. No automatic translation to arbitrary PV1/TV0 presentations or named-circuit hull omissions. The native papers now verify packed traces, actual finite CNF selector folds and exact size, and expanded physical interpreter. Detailed status and independent review in REVIEW_THIRD.md and THIRD_PASS_AUDIT.txt. Reproduce full frozen modules using verify_thirdpass.sh after pinned setup. Separate post-paper work FiberTypeRestriction and RankOneStability should not inflate manuscript theorem counts.

## Pass 4 (Cycles 1022–1024)

StandardV0 and MonotoneTV0 now prove an exact two-sided syntactic independence theorem for PowerSentence in the checked literal V0 calculus and canonical V0+MCVP TV0 axiom extension (both real standard and nonstandard models verified; CN published equivalence cited). ChoiceHull supplies actual semantic finite named term hull with explicit ambient string omission, not a circuit-bounded named hull. New manuscript kernels include literal native clock/body bounded formulas, real ultrafilter finite extension, and actual physical interpreter-to-packed-machine bridge. See FLAGSHIP_THEOREM_LEDGER_1024.md at the research/atg level and each per-paper status for exact main manuscript statements and remaining obligations. Verify pinned sources using verify_fourthpass.sh; no full manuscript theorem claimed merely from declaration count.

## Pass 5 (Cycles 1025–1027)

Actual native static rank/header formula, finite LCC first-success subroutine histories, literal modular prefix syntax and exact standard packed scanner reductions checked. Actual ordinary grammar G_J bytes/decoding and local CYK work approach Paper I POW2; full literal target theorem still separate. Actual executable bounded selector and fixed-numeric/length bounded-formula Boolean compiler enable precise resource-hull work. G1025 sparse PLS point kernels and L1025 c.e. promise lowering remain separate. Reviewer ledger FLAGSHIP_THEOREM_LEDGER_1027.md and FOCUSED_REVIEW_1027.md in research/atg. Use verify_fifthpass.sh after pinned setup.
