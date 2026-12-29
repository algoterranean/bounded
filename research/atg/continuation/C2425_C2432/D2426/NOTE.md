# D2426 — kernel-checked actual first-order alias proof transport

## Result

D2418's representation question is strengthened from translation of
open matrices and already-translated derivation contexts to literal
mixed-vocabulary first-order derivations. We now have kernel-checked
elimination of realized numerical function names:

1. All numerical functions realized by a formed code constitute an
   extensional named language. The map from code to numerical function
   is surjective onto these names, and choosing a representative
   induces the identity on functions. Distinct codes name the same
   function iff they agree on all standard inputs.
2. In every model of all universally true open formed facts, two
   extensionally equal codes evaluate identically, so interpretation
   of the chosen name is independent of representative.
3. The alias translation preserves every first-order connective and
   unbounded quantifier. A mixed alias language retains every original
   code symbol literally; translation returns an original sentence
   exactly, without substituting a merely standard-equivalent sentence.
4. Translation commutes with de Bruijn renaming, substitution, bound
   lifting, weakening, and quantifier instantiation.
5. All 22 archived natural-deduction constructors are preserved by
   alias-to-formed proof transport. The only nonlogical base axioms of
   the alias calculus are those whose translations are existing actual
   `BinaryPVProof.Ax` axioms; separate closed premises are handled
   by the actual deduction contexts.
6. Every true universally closed alias-open axiom translates into a
   true universally closed formed axiom. Thus any finite bona fide
   alias deduction of an old sentence, using historical extra
   axioms and all true alias-open axioms, is an actual formed
   deduction of exactly that sentence.

These are exact proof-calculus and syntax results, not an arbitrary
soundness assumption. They show that changes of realized numerical
naming cannot evade the native I2/U1 theorem, once that native theorem
itself has passed replay.

## Scope boundary

The semantic all-FP identification still invokes the external classical
Cobham characterization of polynomial-time numerical functions by
bounded recursion on notation, composition and usual initial functions.
No kernel theorem identifying the complete machine-defined FP class with
`BinaryPVFormation.Code` has been supplied here. In particular,
representability is not inferred from a polynomial bound on output
length. The exact established Lean scope is all names for actual formed
code functions, including their extensional quotient. A particular
externally supplied FP symbol vocabulary can be included when a code
realization has independently been established. The current proof
transport does not claim identification with all alternative textbook
PV₁ proof presentations.

## Replay

Lean 4.26.0, original archived import objects and pinned Mathlib cache.
Four new modules kernel replayed successfully, 23 new named theorems:
- PaperIISemanticNames2426 (7)
- PaperIIAliasSubstitution2426 (8)
- PaperIIAliasDerives2426 (3)
- PaperIIAliasTrueOpen2426 (5)

Additionally, D2418 PaperIIAliasSyntax2418 now replayed successfully
(2 previously pending theorem declarations). Its archived source was
not modified. All printed axiom reports in the five logs use only
propext, Quot.sound, and/or Classical.choice. No sorryAx, no new axioms.

PaperIIAliasNativeI2U12426 contains 7 candidate native I2/U1
corollaries; the four independent syntax/proof modules are already
checked, but this final native module still requires the historical
actual PCM and D2418 principal native module replay. No claim of
kernel-checked actual I2/U1 follows from checking the representation
transport alone.

### Dependency checkpoint

Transitive distinct local modules, excluding own module, with available
original or newly checked olean objects at snapshot; Mathlib omitted.

| Module | Local dependencies | Available | New theorems |
|---|---:|---:|---:|
| SemanticNames | 50 | 50 | 7 checked |
| AliasSubstitution | 52 | 52 | 8 checked |
| AliasDerives | 53 | 53 | 3 checked |
| AliasTrueOpen | 59 | 59 | 5 checked |
| AliasNativeI2U1 | 1774 | 871 | 7 pending |

The shared native archive replay was at 836/1774 in its main log,
with the separately replayed syntax modules bringing the final alias
corollary's available dependency count to 871/1774. The large
historical dependency build was not duplicated, interrupted, or
modified in this cycle. D2418 native proof source remains pending
end-to-end replay. No commit or push.
