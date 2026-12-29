# D2418 — exact I2 and U1, native binary formulation

## Scope

This installment concerns I2 and U1 of the seven-results manuscript.
It targets the historical closed sentence `BinaryTDec`, defined exactly as
`BinaryPVLiteralGrammar.closed PaperI.OrdinaryVerifier.OrdinaryTDecFormula`,
and the archived `BinaryPVProof.Derives` finite derivation relation.
It does not replace that sentence with an arbitrary proposition.

- U1: native PCM (or native IOUS, using its proved implication to PCM)
  entails nonderivability of the negation of the historical terminal SAT
  sentence. No assumption of standard `PneqNP` is needed in this direction.
- I2: native PCM or native IOUS, together with standard `PneqNP`, entails
  nonderivability of both polarities.
- The completed proof source extends the original sharp induction theory
  by every standard-true universally closed formed open formula. Neither
  effective enumerability nor any unverified proof-soundness axiom is
  assumed. The proof reconstructs the actual quotient model and uses
  its proven open-coordinate property.

## Files

- `PaperIISevenTrueOpen2418.lean` is the primary exact native
  implementation. It imports the actual historical assembled proof and
  builds the genuine positive model rather than postulating it.
- `PaperIIAliasNumerical2418.lean` translates symbol names that possess
  actual intrinsic formed-polynomial-time code representatives into the
  historical code syntax, with standard semantic equivalence.
- `PaperIIAliasSyntax2418.lean` states the corresponding translation
  theorem for arbitrary historical binary structures.
- `PaperIIRealizedOpen2418.lean` specializes the translation to real
  PCM source quotient semantics and transfers every true open alias fact.
- `PaperIISevenAliasTransport2418.lean` formalizes elimination of true
  universal-open alias axioms after code translation, giving identical
  provability on original formulas.
- `PaperIIBinarySourceSharpSlim2418.lean` refactors the earlier source
  sharp-induction implementation without the historical unrelated
  standard-machine equivalence imports.
- `PaperIISevenPositiveSlim2418.lean` is an alternative direct native
  positive-model implementation. `PaperIISevenSlimBridge2418.lean`
  provides the exact bridge of intrinsic sharp syntax to the historical
  sharp predicate and the same closed sentence. The slim variant saves
  only about 20 archive modules, so it is not a substantive shortcut.

## Explicit mathematical boundary

A named function with a chosen formed representative is not itself a
kernel proof that *every* semantically polynomial-time numerical function
has such a representative. The usual external Cobham characterization is
required for that full language identification. These modules do not
postulate it or mistake a polynomial output size estimate for a time bound.
Nor do they identify the specific archived binary calculus with every
possible textbook presentation of PV₁ by fiat. The exact target is the
archived binary calculus and its displayed universal-open extension.

## Replay status

Lean 4.26.0, actual Mathlib cache. The numerical alias translation has
been kernel checked against the original historical dependencies, with
only `propext` and `Quot.sound` in its axioms report. The full I2/U1
source is **pending end-to-end replay**, not verified by the successful
numerical translation. Its import closure contains approximately 1,767
historical local modules (including 516 PNP modules). The root replay
process is working through that closure; the historical source is not
modified. Any source awaiting replay must be treated as a candidate
formalization until its own CLI check passes without errors or sorryAx.

No new axioms, `sorry`, or `admit` are declared in the supplied source.

### Exact replay checkpoint

Static transitive local import graph, counting distinct local modules
and excluding the file itself; available means an olean exists in one
of the current root/syntax/alias replay trees. Mathlib is not included.

| Module | Local dependencies | Available at snapshot | Theorems in source |
|---|---:|---:|---:|
| AliasNumerical | 7 | 7 | 2 |
| AliasSyntax | 49 | 44 | 2 |
| BinarySourceSharpSlim | 193 | 43 | 5 |
| RealizedOpen | 176 | 44 | 1 |
| SevenAliasTransport | 1770 | 457 | 8 |
| SevenPositiveSlim | 1749 | 456 | 6 |
| SevenSlimBridge | 1770 | 457 | 5 |
| SevenTrueOpen | 1767 | 457 | 17 |

Totals: 8 Lean modules, 46 explicitly named theorem declarations,
2 kernel-replayed new theorems; 44 declarations remain candidate
source until their own replay succeeds. The smaller AliasSyntax module
was waiting on the final five original local imports at this snapshot.
The native I2/U1 theorem source has NOT been independently checked in
this turn. The logs and hashes are included for the next replay.

The numerical alias replay command was run in the source module folder
using the pinned Lean binary, a Mathlib LEAN_PATH from its own Lake
environment, and original checked dependencies. Its successful
`#print axioms` log is `alias-numerical.log`; no sorryAx.
