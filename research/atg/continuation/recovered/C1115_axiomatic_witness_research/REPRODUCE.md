# Reproduction for C1115 research note
The ZIP collects C1110–C1115 source and outputs. This is a private mathematical research note; not a complete Lean formalization of bounded arithmetic.
1. Run sha256sum -c SHA256SUMS.txt from the ZIP root.
2. Lean version pinned: 4.26.0, core Lean only. Run lean on each .lean file in c1112_checkpoint/c1110, c1112_checkpoint/c1111, c1112_checkpoint/c1112, c1113, c1114, c1115. The 51 central printed axiom reports use only standard logical axioms; old GuardedInterval1111 has harmless unused-variable warning. No sorryAx.
3. Run each check_*.py (Python 3 standard library only) in the listed directories; includes cross-block finite field rank checks, relative seed averaging, prefix table and CNF checks, and weighted joint-status encoding.
4. Build PDF with tectonic -X compile Axiomatic_and_Witness_Information.tex in c1115, or standard LaTeX twice. 11 pages, 18 distinct external reference links, figures and references inspected. C1112 PDF/TeX is also included for the equal-power premise.
5. C1115_AUDIT.md records the exact scope and close prior art; not all external mathematical proofs are formalized. No publication-priority claim or P vs NP result.
