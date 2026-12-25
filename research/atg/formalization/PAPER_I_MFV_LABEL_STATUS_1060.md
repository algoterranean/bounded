Cycle1060. Literal MFV gate-label acquisition is now checked. All four
preserved Cycle1059 drafts replayed on the pinned kernel; actual
bounded endpoint lookup, bounded packed residues, physical raw MFV
header/G/I/marker assembly, and reverse guarded conditional transfer
are now checked modules, not merely drafts.

The actual source AND/OR label constructor does not depend on a
count or on X. For every genuine heap node v, the global label is true
exactly when v is a nonzero address whose binary depth is g+3u+2,
its host-slot quotient falls below P+(t+1)q (P=2^g), and every relevant
two-bit residue-slot digit at offset 3i, i<=u, is less than q.
The preceding blocks and final two-bit partial block are evaluated
from the genuine binary address; all invalid residue and constant
host padding is OR, as in the actual full copied Perfect tree. The
literal bounded sourceLabelBody uses bounded numeric power and
division witnesses, and a bounded universal over the relevant residue
digits. sourceLabelProg is actual AProgram bounded comprehension;
sourceLabelProg_run gives exact trimmed heapLabels at every coordinate.
This establishes the entire G field, including all physical padding,
not the I leaf field.

Modules:
- PaperIMFVLookupFormula: 2 literal bounded digit and endpoint lookup lemmas.
- PaperIMFVMetadataPack: 5 numeric metadata bound and digit read lemmas.
- PaperIMFVAssemble: 5 raw fixed-width physical emission/padding lemmas.
- PaperIMFVGuardedReverse: 2 conditional named reverse transfer lemmas.
- PaperIMFVPathArithmetic: 9 exact heap-address prefix/quotient/digit lemmas.
- PaperIMFVSourceLabel: 6 actual residue-tree label lemmas.
- PaperIMFVSourceHostLabel: 3 actual host/padding label lemmas.
- PaperIMFVSourceLabelFormula: 1 literal bounded AST equivalence.
- PaperIMFVSourceLabelProgram: 2 actual AProgram output/environment lemmas.

Remaining: actual named leaf I field via bounded state/digit metadata
for the selected residue path; then actual source raw M_t word and
full bounded reverse Y array (host OR and residual endpoint branches);
then same-hull terminal countermodel and actual standard native MFV
decision machine. No unconditional thm:mfv closure or bare V0
provability claimed. The model-level converse remains conditional on
the actual reverse array being named, not inferred from standard
recursive array existence.
- PaperIMFVNamedLabels: 1 exact acquisition theorem specialized to named least dyadic parameters.
