# Reproducing the four papers and Lean formalizations

The four front-page preprints and editable TeX sources are in [papers/](papers/). The original archived manuscript versions, figures, theorem crosswalks and research history are in [research/atg/manuscripts/](research/atg/manuscripts/). Some PDF local cross-references use relative links to other historical PDFs; open the copy in the archived manuscript directory if you need those companion links.

## Quickstart

Clone this repository (private repository access is required), then install Python 3.11+, Git, and [Elan](https://github.com/leanprover/elan).

```bash
elan toolchain install leanprover/lean4:v4.26.0
python3 scripts/verify_archive.py
python3 replay-portable1093.py --check
python3 replay-portable1093.py --module TwoSortedSemantics
python3 replay-portable1093.py --module MathlibModelTheorySmoke
python3 replay-portable1093.py --jobs 2
```

The first two checks verify immutable archived bytes, the exact 516 PNP source dependencies, the 2,226 audited research source modules and their import graph. The subsequent commands rebuild selected or all Lean source modules in a fresh ignored build directory. The complete replay may take many hours. No compiled research objects are used. The script pins Lean 4.26.0 and Mathlib v4.26.0, verifies the upstream commit and locked dependency versions, and can rebuild Mathlib from source using `--no-mathlib-cache`. See [PORTABLE_REPLICATION_1093.md](PORTABLE_REPLICATION_1093.md) for details and prerequisites.

## Target individual flagship theorems

The following source-only replay commands select each module and all its local dependencies. They are useful alternatives to rebuilding the full 2,742-module closure.

    python3 replay-portable1093.py --module GrammarClosed
    python3 replay-portable1093.py --module PaperIIBinarySATFinal1071
    python3 replay-portable1093.py --module PaperIIIInterpreterFullPathOrder
    python3 replay-portable1093.py --module PaperIVSeries1084BinaryIndependence
    python3 replay-portable1093.py --module PaperIVCompletePassCompiler1092 --module PaperIVClassBoundary1092
    python3 replay-portable1093.py --module PaperIVRankClosed1093 --module PaperIVPhysicalMultiwordTotal1093

The final Paper IV audit in [cycle1093_paperIV_reference_checks.lean](research/atg/results/G/cycle1093_paperIV_reference_checks.lean) records the exact 93 named probes and their [checked output](research/atg/results/G/cycle1093_paperIV_reference_checks.txt). The final class-boundary result still has the two explicit native-machine implementation premises documented in [VERIFICATION_STATUS.md](VERIFICATION_STATUS.md).

## Rebuild the four PDFs

Install TeX Live with pdfLaTeX, TikZ, AMS math/fonts and hyperref. Run:

```bash
scripts/build_papers.sh
```

The output goes into `.replication/papers/` and the committed audited PDFs remain unchanged. The script makes a temporary compatibility copy of Paper III in which a TikZ loop variable named `\label` is renamed to `\cellText` to avoid collision with the protected LaTeX command in TeX Live 2026. This affects no mathematical content and preserves the archival source. It performs two passes to resolve references.

## Large archived experiment

One generated fixture over GitHub's 100 MB per-file limit is stored losslessly as gzip. All manifest checks handle that compressed representation directly. To regenerate its original path for historical experiments:

```bash
gzip -dc research/atg/experiments/ground_stage/append610_stage/stage.json.gz > research/atg/experiments/ground_stage/append610_stage/stage.json
```

The restored file is intentionally ignored by Git. The original cache artifact `Mathlib_Hall_Finite_1071.ltar` is omitted because the pinned official source is acquired and checked by the portable replay script. See [ARCHIVE_TRANSFORMATIONS.json](ARCHIVE_TRANSFORMATIONS.json). Neither the compressed fixture nor omitted cache is needed by the Lean source-only replay.

See [VERIFICATION_STATUS.md](VERIFICATION_STATUS.md) for exact theorem scope and the distinction between the completed formal proofs and open bridges.
