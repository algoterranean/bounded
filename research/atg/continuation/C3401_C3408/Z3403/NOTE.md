# Z3403 — actual search prefix initialization in arbitrary PA models

**The start premise of ROOT3399's searchPrefixTotal3399 is discharged.**
The theorem `actualSearchInitialGrid3403` says that for any arithmetic
model of literal PA, internal q,b,n,T,e,R,F, with the actual historical
search static checker (including rank table of R), and marked input F
of length n+1 with top marker bit n, there exists an actual represented
marked packed grid W satisfying `SearchPrefix3399 ... k=0 ...`. No
initial-grid construction or standard-model witness supplied as a premise.

The construction uses literal markedRowGrid2965 at rank header
B=(q+2)b and row width d=q+2+n+2+8(T+1), with exactly T+1 rows and
marker at B+(T+1)d. The actual numeric rank bits copy the supplied
static checker rank table; the same search fullCodeFormula continues
to hold with the new rank-area word. Each row is initialized with the
same five hot offset bits (state0, input0, both tape head0 positions,
output-length0). At row0 this gives full one-hot shape, all two-bit
work cells blank, and **all output payload bits zero**. Future row
defaults are harmless: prefix0 does not check them, and the successor
grid proof must overwrite them. Literal initialHotD uses equality
tests on actual numeric offsets and appears inside marked row-grid
comprehension. It is not an external predicate assumption.

## Verified components

- SearchInitGeometry3403: 9 fresh prints, all six interval bounds for
  state/input/head/cell/length/output bits, head and cell index
  injectivity, exact address map to rowAddr2965 for arbitrary internal
  row i (including low bit via successor). These are useful for the
  actual successor step.
- SearchStatic3403: 2 fresh prints. Actual fullCodeFormula .search
  destination rank preservation and complete search static checker
  transport with same input/code when the rank prefix is preserved.
  Reuses the exact historical rankLocalKeep3253, not a decision-only
  static checker.
- SearchHot3403: 8 fresh prints. Literal DFormula exactness of initial
  row hot predicate, actual hot coordinates have the claimed lane
  ranges, exhaustive state/input/head/cell/len/payload classification.
- SearchInitial3403: 2 fresh prints. Actual physical row field facts
  including both cell bits, and final existential marked grid with
  original dynInitial .search and sShape at row0; no step below zero.

Native controls: 64 actual historical two-work search grids, 9,824
represented marked bits. Using actual native serialized codes with
q=1,2,3,8, four raw inputs and T=0,1,2,5, compare the constructed
literal initial row bit-for-bit to the actual historical N.Machine
start frame, header/geometry and top marker. All match.

Pinned Lean 4.26.0 all four final module replays clean with 21 principal
printed theorem audits, zero axiom-free, standard Lean axioms only,
no sorryAx/errors. The final SearchInitial log has unused-simp-argument
warnings only. Replay script builds these four source modules in a
fresh temp directory from the exact retained imported cache; source
manifest sealed.

## Remaining boundary

ROOT3399 induction now needs only its actual one-step extension
premise (plus a given real static code/rank and marked F, which is
not an extra hypothesis beyond historical validity). D3404/ROOT are
working on extension. This does **not** yet assert full historical
search trace existence at arbitrary internal time T without that
extension, elapsed-time bound, actual W_e width scan completion,
all-model wrapper SAT correctness, or ordinary D independence.
