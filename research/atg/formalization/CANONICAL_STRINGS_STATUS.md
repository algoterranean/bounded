# Canonical finite-set string model and literal V0 base satisfaction

Pinned Lean 4.26.0, official mathlib4 v4.26.0. New source
`CanonicalStrings.lean` (36 theorem declarations) and
`BoundedCanonicalTransfer.lean` (4 theorem declarations), built on the actual
Mathlib ultrapower and arithmetic cut from NonstandardArithmetic/NonstandardStrings.
No introduced axioms, sorry, admit or proof by appeal to unproved mathematical statements.

## 1. Actual canonical string model

The standard canonical representation is a finite Boolean list which is empty or
ends with true. The recursively defined `trim` discards trailing false bits only.
Theorems establish canonicality, idempotence, exact preservation of every true-bit
predicate, nonincrease of length, in-range support, true last bit for nonempty
canonical lists, and equality of two canonical lists when every bit agrees.

`trimS` is defined on the **actual** filtered quotient of raw lists; quotient
well-definedness follows from coordinate congruence. Canonicality means being a
fixed point of trimS and is equivalent to having canonical representatives on
an ultrafilter-large set (not an imposed new string length). The ambient canonical
strings have bit-bound, last-bit and extensionality properties.
`canonicalCut` takes exactly those canonical quotient strings whose length lies
in the existing proper arithmetic initial cut, and restricts number operations,
length and membership accordingly. `canonicalInclusion` is a proved actual
number-initial embedding into the previously mechanized ambient raw-word system.
`canonical_absoluteness` gives exact bounded-number formula transfer, including
string equality, with this actual embedding.

`canonical_comprehension` proves every matrix of the shared bounded-number
grammar and every cut number bound has an actual canonical witness of length **at
most** that bound. The raw-witness coordinate construction is reused, then trimmed;
all bits survive, and the new length belongs to the cut by actual initiality.
Membership in the output is precisely the in-range formula truth. The cut last-bit
and extensionality theorems hold for **actual cut values**, not merely standard
list examples. Extensionality over only cut-number parameters uses the bound:
any true bit in either cut string lies at an index in the initial cut, so
agreement there forces all ambient bits to agree.

`nonstandard_canonical_cut` gives a canonical cut string with length unequal to
every standard numeral and an explicit canonical omitted string (whose length is
larger than every fixed standard polynomial in the distinguished base).

## 2. Exact base semantic axiom list and complete comprehension scheme

Primary source: Cook and Nguyen, *Logical Foundations of Proof Complexity*,
Chapter 5 §5.1, Fig. 5.1 and Def. 5.2–5.3 ([author draft at institutional
host](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=97)).
The machine-extracted Fig.5.1 L2 row loses "+1"; cross-checked against
[Stephen Cook's own slides, p.18](https://cse.buffalo.edu/events/eagl2008/slides/cook.pdf#page=18)
and [Nguyen–Cook, Fig.1 and §2.2](https://www.cs.utexas.edu/~tocl/a/438nguyen.pdf#page=6).
These corroborate the exact L2 successor/length implication and all fifteen formulas.

`Basic.allAxioms` contains all 15 literal 2-BASIC matrices using the actual shared
number/string syntax and all-parameter closure:

- B1–B6: successor nonzero/injective, recursive addition and multiplication equations.
- B7–B11: order antisymmetry, weak arithmetic monotonicity, least zero, totality,
  characterization of ≤ by strict successor order.
- B12: bounded predecessor existence for nonzero x. The existential is a genuine
  de Bruijn bounded number binder and the witness equality uses the old x at
  index 1. The standard witness is Nat predecessor; no extra predecessor function
  symbol assumed in the cut.
- L1 membership implies strict length bound; L2 successor equality to length
  implies bit membership; SE equal lengths and in-range membership agreement
  imply string equality.

`Basic.number_axioms_standard`, `Basic.universal_ambient` and
`Basic.number_axioms_cut` prove all B1–B12 through standard satisfaction, actual
coordinate bounded Łoś, and concrete initiality. L1/L2/SE are proved directly
for the canonical string system. `Basic.basic_cut` establishes every listed
axiom universally. `V0Semantic` combines that list with the entire bounded-
number comprehension schema, and `canonicalCut_V0_semantic` proves it for the
actual canonicalCut.

This is now a genuine bare-base **semantic** construction for the stated old
two-sorted signature: 0,1,+,×, length, number/string equality, order and bit
membership, propositional connectives and arbitrarily nested bounded number
quantifiers, string parameters only. Strict bounds are expressible with ≤ and
inequality, as used in SE. It supplies the CN 2-BASIC plus Σ0^B-COMP model
conditions with no missing semantic predecessor/last-bit/canonical axiom. The
syntactic proof calculus and alignment of its full unbounded axiom closures
are being checked separately in V0Syntax/CanonicalV0Proof in this cycle.

## 3. Transfer of bounded-output total standard relations

`BoundedCanonicalTransfer.lean` gives the further checked
`bounded_witness_transfer`: for any literal bounded matrix p whose output string
is its newly prepended string parameter, and actual old-parameter number term b,
assume every standard number/canonical-string valuation has a canonical output
of length ≤ evaluated b realizing p. Then every valuation in canonicalCut has
such a canonical output within its corresponding bound, realizing p in the cut.

Proof uses the actual existing ultrafilter and coordinate witnesses. Every old
canonical string representative is individually trimmed, so the entire sequence
of coordinate string parameters is simultaneously canonical without a false
countable intersection argument. The actual number term and bounded matrix
coordinate theorems transport the bound and correctness. Initiality retains the
output's length, and checked cut absoluteness transports correctness to the cut.
There is no premise asserting ambient output existence or cut closure under an
unproved function. This is a useful true-bounded-output theorem for literal
matrices and term bounds; it is not yet a theorem that all intended TV0 axioms
or broader polynomial-output schemes in the manuscripts have this exact shape.

## 4. Boundaries

No model of the manuscript's specially restricted computational term hull,
no lower bound or contradiction for a native SAT refuter, no full PV/TV0
expanded-language axiom list, no proof of arbitrary circuit-class omission,
and no actual ATG independence theorem are obtained merely from this
construction. In fact a canonical polynomial-length cut keeps every uniformly
polynomial-length actual witness of the standard relation specified above,
so different additional restrictions are needed for small-witness omissions.
The new model is real and proper, but not automatically the model needed for
the hardest conclusions.

Reproduce after installed pinned toolchain and Mathlib via
`bash research/atg/formalization/verify_canonical.sh --audit`.
The script creates isolated temporary module outputs and audits all 36 new
canonical theorem declarations, followed by all four bounded-witness transfer
axiom prints. All observed dependencies are the standard Lean foundations
propext, Quot.sound and Classical.choice only.
