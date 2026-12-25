# P323 · Standalone simultaneous-switching / trace-independence manuscript

Cycle 323. Private review draft, not submitted. Based on [E316](../E/cycle316.md), [Z297](../Z/cycle297.md), [L314](../L/cycle314.md), [L22](../L/cycle22.md), [PI-36](../../proofs/graded-traces.md), [PI-33](../../proofs/transfer.md), [Z28d](../Z/cycle28.md), [D94](../D/cycle94.md), [X322](../X/cycle322.md), [second E316 audit](../X/cycle316_second_audit.md), and [publication notes](../../E316_PUBLICATION_NOTES.md). The attributed author is a placeholder for Patrick Sullivan's review.

## Deliverable

- [Standalone LaTeX](../../manuscripts/PMM_Trace_Independence.tex)
- [Compiled 18-page PDF](../../manuscripts/PMM_Trace_Independence.pdf)

The title is **Simultaneous Connectivity Switching and the Unprovability of a Quadratic SAT-Search Lower Bound in Intermediate Trace Theories**. This is a standalone manuscript, not an excerpt from the 379-page comprehensive paper.

Sections cover the full tagged-child encoding count and common decision-tree progress lemma; the polynomial-size constant-depth PMM lower bound with arbitrary subpower fan-in gates; the exact marked v1 native table, supplied positive CNF and inclusive clock; the hereditary function hull and finite-list witness extraction; the bare positive lower-bound nonproof for all proper V⁰+Bα stages, their union, and separately fixed-machine subpower-prefix grants; the same fixed ten-op interpreter, internal polynomial padding and MCVP compiler, endpoint equivalence and independent finite-field strictness proof; and standard finite-floor equivalence via actual dictionary repair. The mixed positive-prefix plus negative-tail formulation is included only with the distinct short-trace repair. No claim for pure negative L⁻, unbounded parity/threshold, TV⁰ endpoint, PV₁, or unrestricted refutation.

## Related-work comparison, exact scope

Incorporated [P324](cycle324.md)'s closest antecedents: Beame–Impagliazzo–Pitassi 1998 graph-specific switching proof; Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam ITCS 2020 §5.2.1 Theorem 52 / Lemma 56 ordinary-bit restriction locality method; Pich APAL 2015 §5, Proposition 6.1 and Corollary 6.1 positive-computation witness nonproof for fixed large-degree circuit bounds in V⁰; Rossman 2024 permutation formula tradeoffs; Oliveira–Santhanam 2015 modular-oracle Majority bound; Cook–Nguyen Chapter VIII; Müller polylogarithmic cuts; Ghasemloo–Cook typed scale-indexed theories; LEARN-uniformity and Oliveira survey. No claim of first positive-trace lower-bound nonproof, first arbitrary-gate restriction argument, first scale-indexed hierarchy, or literature priority. Oliveira OP4.3/4.4 have different proof questions and are not solved. Reverse nonproof is explicitly conditional on standard truth of L₂ (P≠NP sufficient), unlike unconditional forward nonproof. Term hull and named functions are external model constructions, not provable totality in the old language.

Independent reviewers X330 and editor331 provided constructive feedback; final source includes exact grammar boundaries and polynomial trace ceiling, parity flip iff sixth block bit is one, padded input bit X(x)=1, fixed bound K(N)=N^{o(1)} across arbitrary gates, proper soundness scope, and direct close-prior literature citations. Their paper proofreading is not formal verification or publication peer review.

## Build/checks

Ran from `research/atg`:

    XDG_CACHE_HOME=/workspace/scratch/b5b7365c2bdb/pnp-tools/tectonic-cache tectonic --keep-logs --outdir manuscripts manuscripts/PMM_Trace_Independence.tex

Final exit 0; PDFInfo 18 pages, US letter (612 x 792 pt), 175186 bytes; text extraction confirmed theorem statements and bibliography, first page visually checked. Final log contained no warnings, overfull boxes, unresolved references or undefined citations. SHA-256:

    b7d0b6fc04d7c8ef305e02ca82437e02c51a569eb98f9a2b1c1f0c8101248e88  manuscripts/PMM_Trace_Independence.tex
    2cf8293c99b06d7ea2518b202626a6e3f587fe9938b560ec170ddf7f43fb30df  manuscripts/PMM_Trace_Independence.pdf

The paper proof of the simultaneous lemma and its transfer are audited but not independently formalized in Lean. Build success is not a mathematical certification. Human expert review, especially whether the graph-specific simultaneous lemma is an immediate corollary of a known stronger switching theorem, remains needed before submission.
