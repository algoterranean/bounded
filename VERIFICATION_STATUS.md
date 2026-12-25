# Verification status — 25 December 2026

This repository is a research snapshot at **ATG Cycle 1088**, not a claim of external novelty, publication acceptance, or verification of every line of prose. The independently audited Lean development contains **2,123 top-level research modules and 15,753 named theorem/lemma declarations** (excluding the 516 frozen PNP dependency modules from that research-module count). The last cycle replayed 31 new modules and 206 new declarations; prior source hashes were unchanged. Supporting lemmas, related formulations and equivalences are included in the count. They are not distinct research breakthroughs.

- [Full Cycle 1088 audit](research/atg/formalization/SIXTYSECOND_PASS_AUDIT.txt)
- [Cycle 1088 theorem ledger](research/atg/FLAGSHIP_THEOREM_LEDGER_1088.md)
- [Paper I audit](research/atg/manuscripts/PAPER_I_Lean_Consistency_Audit_1076.md)
- [Paper II audit](research/atg/manuscripts/PAPER_II_Lean_Consistency_Audit_1076.md) · [Paper III audit](research/atg/manuscripts/PAPER_III_Lean_Consistency_Audit_1076.md) · [Paper IV source crosswalk](research/atg/FLAGSHIP_THEOREM_LEDGER_1088.md)
- [Original archive SHA-256 manifest](research/atg/SHA256SUMS.txt)

## Scope of each paper

**Paper I.** The specified grammar, terminal-time and weak trace-SAT statements have the scope described in Theorems 1–2 and the exact-formulation sections. The natural non-context-freeness statements and selected fixed-degree time lower bounds use explicit arithmetic models and source presentations. Neither the implication bridge nor the standard truth of the fixed-degree SAT lower bounds establishes unrestricted P vs. NP independence.

**Paper II.** Conventional SAT total-decision independence has the additional PCM or IO-US premise alongside P ≠ NP. The hard negative anchor follows from P ≠ NP alone; degree-preserving cone compression is checked for the stated old formula family and projection conditions. Newly generated term coverage, and independence of conventional P vs. NP from P ≠ NP alone, remain open.

**Paper III.** The results give specified full dense prime-indexed chains, real-cut and mixed-resource spectra, and finite/compact-family deductive orders. Continuum-many distinct theories with matching individual resource profiles are in the constructed families, not a classification of every intermediate theory. The Pareto frontier uses a stated externally imposed budget; it is not an intrinsic conservation law or a consequence of No Free Lunch.

**Paper IV.** The literal stationary-series representation independence is proved for V⁰ and TV⁰ (for the given unary and binary formulations); an extension to PV₁ is not established. The proposed translated elliptic-curve relation-ideal construction remains unfinished. The exact field degree and rank/certificate theorems concern the explicit models/formulations in the manuscript. The ordinary compact-coordinate ModₚP-completeness and uniform #P-hardness proof uses actual counting reduction semantics; Lean checks binary-input parsing, exact field residues, parsimonious typed-circuit/CNF reductions, unique accepted masks, bounded-register bit passes, and the exact layered native verifier tableau. **The native-layer-to-typed-program adapter, complete native parser/emitter/CRT execution and hardware-independent polynomial-time class composition remain pending.** No complete end-to-end native complexity-class proof is claimed in this snapshot.

Machine checking shows that the stated Lean declarations follow from their explicit definitions and assumptions. It does not replace an external mathematical review of the modeling choices, novelty, or all manuscript-level statements. The papers' formal-coverage sections and source crosswalks describe relevant premises and remaining formalization tasks.

## Archived research and packaging

The source archive originally had 6,498 manifest entries. Every entry was verified against the original SHA-256 manifest before packaging, and all 516 PNP files were reconstructed from the three frozen source directories and checked against their exact full-source manifest. The four front-page PDF/TeX pairs are unmodified byte-for-byte copies of the canonical manuscript revisions. One generated file exceeding GitHub's 100 MB limit is included as lossless gzip; one small compiled Mathlib cache is omitted, since replication rebuilds Mathlib from pinned source. See [ARCHIVE_TRANSFORMATIONS.json](ARCHIVE_TRANSFORMATIONS.json) for exact paths, original sizes and hashes. No compiled Lean objects are required for source replication.
