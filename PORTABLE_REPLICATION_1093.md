# Reproduce the four-paper Lean source package (Cycle 1093)

This procedure is independent of the research machine and its private caches.
The package includes the exact **2,226 audited ATG Lean modules** and
**516 transitive PNP Lean source dependencies**. The historical audit
records 16,378 named declarations; that count is not a claim that every
manuscript line has a separately machine-checked counterpart. See the
paper-specific theorem ledgers and status files.

The source-only replay verifies all 2,742 module hashes, checks the exact
import graph, uses the official pinned Lean and Mathlib versions, then
kernel-checks each module in a fresh local output directory. It rejects
Lean errors, sorryAx, sorry warnings and nonstandard axioms in
the emitted #print axioms records. Existing #print axioms coverage is
not uniform across historical modules; the full build elaborates all
their included theorem bodies, but does not newly print the axioms of
every named declaration.

## Requirements

- Python 3.11 or newer is recommended for the complete quickstart, plus Git and a supported native Lean host (macOS or Linux). The Lean-only replay script targets Python 3.9+, but that lower version has not been freshly tested for the full workflow.
- Official Lean leanprover/lean4:v4.26.0, commit
  d8204c9fd894f91bbb2cdfec5912ec8196fd8562; install with Elan:
  elan toolchain install leanprover/lean4:v4.26.0.
- The root lean-toolchain should select leanprover/lean4:v4.26.0.
- Initial Mathlib and package retrieval needs network access. The script
  checks Mathlib v4.26.0 commit
  2df2f0150c275ad53cb3c90f7c98ec15a56a1a67 and its official locked
  lake-manifest.json, all package HEADs, Hall finite source and the four
  PDeriv dependency source hashes. No cloud .olean, Linux archive or
  research workspace path is needed.
- Lean replay is substantial. Allow many hours and adequate disk and RAM.
  The default is two concurrent processes; decrease --jobs on a
  memory-constrained machine. The --no-mathlib-cache option can be
  considerably slower because it builds the required official Mathlib
  dependency targets from source.

## Commands

In the replication repository root, with the portable script located
either at root or in scripts/ (adjust the command path if needed):

    python3 replay-portable1093.py --check
    python3 replay-portable1093.py --module TwoSortedSemantics
    python3 replay-portable1093.py --module MathlibModelTheorySmoke
    python3 replay-portable1093.py --jobs 2

The first command checks local source hashes/topology with no network.
The next two are small core and Mathlib smoke tests, then the last replays
all 2,742 modules. To reproduce one named audited module with all its local
dependencies, use --module MODULE. Repeat the option for several modules.

The script creates an isolated output under
.replication/replay-<UTC timestamp>/ for each new run. It stores
olean/, logs/, and replay.jsonl with source and output hashes.
It does not reuse previous project objects. Use --output NEW_DIRECTORY
for an explicit fresh destination. Keep build/cache directories out of Git.

Mathlib's official release cache is optional; if a required Mathlib module
is missing, the script falls back to Lake's build of the pinned source. To
avoid downloading prebuilt Mathlib objects entirely, use
--no-mathlib-cache. If you already have the exact clean official Mathlib
checkout, use --mathlib /path/to/mathlib4 to avoid cloning it. The
script checks the official source/manifest before proceeding. Its own
default checkout is .replication/mathlib4.

## Thesis/manuscript PDFs

The four canonical TeX/PDF pairs are in [papers/](papers/). Install TeX Live with pdfLaTeX, TikZ, AMS math/fonts and hyperref, then run from the repository root:

    scripts/build_papers.sh

This helper uses a temporary compatibility copy of Paper III for TeX Live 2026, preserving the archived source, and rebuilds all four current editions in an ignored output directory. Use the paper-specific theorem crosswalks and Lean audit for the precise record of formal coverage; rebuilding the PDFs does not certify mathematical claims. See [REPRODUCING.md](REPRODUCING.md#rebuild-the-four-pdfs) for details.
