Cycle1061 verified source construction. A numeric single-path walk
uses the real binary heap address: pairDigit at 3i+1, sideDigit at 3i.
Legal slots, binary selected input index, and descending residue state
are proved exactly on actual copied residue-tree paths. The packed
state sequence uses one number K<4*(2^h)^2 and binary path index L<2^h.
Local digit equations force their exact final values; no recursive
sibling evaluation or missing prefix array is used. Actual old-language
walkStepBody, walkBody, and composable walkAt predicates are proved
equivalent to the true metadata relation at all standard coordinates.

The literal sourceLeafBody tests exactly the actual physical leaf
by a host-slot quotient, explicit constant padding, bounded path
metadata and one actual input bit (q=2 or 3). Its actual AProgram
sourceLeavesProg produces trim(heapLeaves) by bounded comprehension
at the actual dyadic parameters. namedSourceProg then uses the
previous genuine named complete gate-label field and physical
assembleProg to produce exactly heapWord(mfvHost), including unary
header, delimiter, both fixed-width arrays, and final marker.

Verified modules:
- PaperIMFVNumericWalk (14 theorems)
- PaperIMFVLeafWalk (3)
- PaperIMFVWalkMetadata (10)
- PaperIMFVWalkStepFormula (2)
- PaperIMFVWalkFormula (3)
- PaperIMFVSourceLeafFormula (1)
- PaperIMFVSourceLeafProgram (2)
- PaperIMFVNamedSource (3)

Remaining: complete actual reverse Y acquisition for partial paths.
For this, use the checked WalkMetadata of a path truncated to complete
three-bit blocks, numeric interval L*2^(remaining height), residue
state K%4, then evaluate using intervalLookupBody at an r=0 node,
OR of two possible branch lookup pairs at r=1, one branch lookup at
r=2, or actual constant padding if the completed path contains an
invalid residue digit. Host-only nodes should OR over all genuine
slot roots in their numeric interval. Then discharge the guarded
reverse witness naming, terminal countermodel and actual standard
MFV native solver. No full thm:mfv proof or bare V0 theorem claimed.
- PaperIMFVNamedForward (1): all source naming hypotheses discharged, actual PosMFV implies MPrefix in the same guarded hull.
