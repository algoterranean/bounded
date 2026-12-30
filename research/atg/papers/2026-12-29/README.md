# Two draft research manuscripts (December 29, 2026)

Private manuscripts for review. Neither is submitted or represented as peer reviewed.

- **Paper A:** total NP search, true universal extensions, and proof-system completeness. The research record and the prior-art assessment are in [Paper A review](../../reviews/2026-12-29_PAPER_A_NOVELTY.md).
- **Paper B:** complexity-class equality in standard arithmetic versus internally quantified machine/certificate sentences in nonstandard models. The research record and the prior-art assessment are in [Paper B review](../../reviews/2026-12-29_PAPER_B_NOVELTY.md).

The [consolidated review](../../reviews/2026-12-29_INDEPENDENCE_REVIEW.md) explains the selection of results and links to their original proof notes and component verification. The manuscripts must be read with their explicit theorem hypotheses and language conventions. In particular:
- True universal-open FP axioms are not all true bounded axioms.
- Standard truth equivalence is not provable equivalence in a weak theory.
- An internally quantified polynomial degree is not a fixed external standard degree.
- A conditional independence result for an operational variant is not a resolution of conventional P versus NP independence.
- Finite Lean checks and native-machine experiments are not a full formalization of the external mathematical/model-theoretic arguments.

## Build

From this directory, run `pdflatex -interaction=nonstopmode -halt-on-error paper_a.tex` twice, and likewise for `paper_b.tex`. Bibliographies are embedded and linked to primary sources. The PDF drafts and editable TeX are supplied together.

## Draft validation

Both PDFs were compiled twice with pdfLaTeX and have embedded vector fonts, working internal references and clickable external references. Text-block positions were checked for clipping. Paper A has 11 pages; Paper B has 16 pages. An independent mathematical review of each principal argument was performed within the stated assumptions and coding interfaces.

`component-replay.log` records the fresh Lean 4.26.0 replay of eight component files across the two papers: 47 printed declaration dependency reports, including 32 without axioms; none reports `sorryAx`. This is not a verification of either full metatheorem. For other cited component logs and assumptions see the verification appendix of each manuscript.

No GitHub push or submission.
