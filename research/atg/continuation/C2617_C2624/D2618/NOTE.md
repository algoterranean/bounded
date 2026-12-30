# C2618 — literal compact instruction projection and model transport

Target: D2610's four-field compact instructions generated exact accepted
full state rows over standard naturals, but the reverse source implication
was not an object-model theorem. A direct existential transfer would be
invalid. Instead choose the instruction by an actual formed code and
state an open identity.

Define the fixed formed Code3 projection on (i,r,s): for i=0 return zero,
otherwise decode metadata fields 3—6 of the actual accepted seven-field
state row r and re-pack them at inner radix B=2^(4|s|). The output is the
existing compact instruction, not a new independent source coordinate.
The same source-aware genRow regenerates the full next row from prefix and
this instruction. The native source checker itself enforces the initial
row at i=0, and its positive-index branch enforces the paid index guard.
Thus for *every* numeric raw word and accepted source row, no parser
validity or external length hypothesis is needed for this normalization
identity (this does NOT establish correctness of malformed raw sources):

    accept(i,p,r,s,raw)=1  ->
       projection(i,r,s)<B^4 AND r<outerBase(s)
       AND genRow(i,p,projection(i,r,s),s,raw)=r.

The actual literal open formula expresses these strict bounds with
successor and the actual formed cap terms. It is universal-open, i.e.
finite environment context of length five with no implicit witnesses.
In every model satisfying this law, full local witness availability is
equivalent to compact local availability. The actual historical binary
cut is a concrete instance via its checked universal-open transfer.
This is exact no-loss normalization and does not assert that either
witness exists; the compact witness existence remains an independent
obligation and no bare-PV/S2 derivation of the normalization identity
is supplied. The 16|s| vs 28|s|² bit-width improvement is inherited
from D2610, not a claim about arbitrary proof size or SAT complexity.

## Verified evidence

Lean 4.26.0, exact archived and C2553–C2616 predecessor source builds:
ProjInstr2618 and NormTransfer2618 each compiled to olean.
9 principal printed axiom audits (2+7), all only permitted standard
Lean axioms; no sorryAx or new axiom. controls.py independently checks
one actual marked native opposite-unit refutation with exact numeric
projection and regeneration of its full row, plus 512 randomized numeric
codec trials (not logical proof checks). See adjacent replay logs.
No ordinary PV/S2 derivability or new independence claim.
