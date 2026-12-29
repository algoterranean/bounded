# A2454 — exact I4/U3 acceptance, remaining strict Cook premise discharged

## Final status

The final two native theorem statements are now kernel checked under only
their published ordinary complexity assumptions:

    ATG.PaperII.FormedStrictCook2454.U3
      (io : IOUS V FP H) (h : ConventionalNPCoNP) :
      ¬ ProvableWith T2PlusExtra (.not BinaryTDec)

    ATG.PaperII.FormedStrictCook2454.I4
      (io : IOUS V FP H) (h : ConventionalNPCoNP) (hne : PneqNP) :
      ¬ ProvableWith T2PlusExtra BinaryTDec ∧
      ¬ ProvableWith T2PlusExtra (.not BinaryTDec)

Here BinaryTDec is D2434's exact historical conventional binary deterministic
SAT total-decision formula; T2PlusExtra is the literal full bounded IND theory
with all true universal bounded axioms, not a generic abstract propositional
model. ConventionalNPCoNP is ROOT2447's ordinary nondeterministic NP=coNP
class-complement premise, proved equivalent to the self-delimiting verifier
version. IOUS is the published actual IO-US hypothesis for the native source.
The positive terminal model and ambient witness agreement use the very same
native source by L2445; the negative half uses the verified conventional
P≠NP-to-standard-false theorem from D2442.

The entire former GeneralStrictCompiler premise is explicitly proved by
exact_general_strict_compiler with no premise. This composes the actual
literal physical TM checker (ROOT2455), direct local tableau CNF (L2445/G2452),
formed field selectors (L2453), exact historical encoded query serialization
(G2452), exact raw assignment acceptance/lift/project (ROOT2455/G2452), and
actual source marker closure and binary term representation. No arbitrary
model, representability closure, native machine compiler, query bit
computation, or witness projection is assumed.

## Verified modules

- FormedStrictCook2454.lean: formed query/projection → actual old-source
  StrictCook, exact marker preservation, represented actual values, general
  compiler and I4/U3 source bridges.
- PhysicalCookAdapter2454.lean: formed bounded open verifier in an enlarged
  context with one unused dummy (including zero-parameter boundary), actual
  paid bound succ t, explicit marker removal and witness marker addition,
  physical lift/project into the native strict compiler interface.
- PhysicalSelectorFamily2454.lean: actual polynomial physical clocks,
  dependent transport from their bit widths to the root's physical program,
  literal formed init/local field selectors, concrete serializer producing
  the exact historical encodeCNF, no selector premise.
- ExactI4U32454.lean: constructs the actual marked PhysicalCook builder and
  exact GeneralStrictCompiler, and closes U3/I4 under only IO-US,
  conventional NP=coNP, and P≠NP for I4.

All four modules kernel-replay on Lean 4.26.0. 34 named theorem declarations;
22 central printed axiom checks, only propext, Classical.choice, Quot.sound
or subsets. No sorryAx, new custom axioms, or unfinished theorem premises.
G2452 also independently verified its corresponding actual marked physical
compiler and actual full numerical-advice strict compiler.

These are conditional independence statements of the specified historical
formal sentence in the exact stated theory. They do not assert P≠NP,
NP=coNP, IO-US itself, or unconditional independence.

## Replay

With the earlier verified objects present, in this directory:

    ./check.sh -o FormedStrictCook2454.olean FormedStrictCook2454.lean
    ./check.sh -o PhysicalCookAdapter2454.olean PhysicalCookAdapter2454.lean
    ./check.sh -o PhysicalSelectorFamily2454.olean PhysicalSelectorFamily2454.lean
    ./check.sh -o ExactI4U32454.olean ExactI4U32454.lean

The corresponding final successful logs are formed-strict.log,
physical-adapter.log, selector-family-final.log, and exact-i4-u3.log.

No archive edits, commits or GitHub pushes.
