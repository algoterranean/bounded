# Actual finite-arity generated V0 hull with concrete ambient omission

Cycle1022. Four new independent modules, 25 theorem declarations, each
printed axioms and compiled clean under pinned Lean 4.26.0 / Mathlib4.26.
The earlier NamedHullAbsoluteness theorem is now genuinely instantiated
with explicitly generated carriers, rather than an assumed closure
structure. These modules do not require arithmetic initiality. They do
not establish that particular numeric initiality actually fails; the
proved proper omission is on the string sort.

- ChoiceHull.lean (17): actual finite Term syntax with numeric/string
  seeds, arithmetic, length, finite tuple constructors, and ambient
  bounded number witness/comprehension function symbols. Evaluation is
  actual structural recursion into typed values with harmless defaults.
  Every represented number/string is precisely a denotation of some
  literal finite term. Ambient scalar selector is a classical choice of
  an actual bounded satisfying number, default zero; correctness proved.
  Comprehension choice uses the actual ambient comprehension property.
  Term-generated carriers have explicit subtype closure and injective
  maps preserving/reflection arithmetic, comparison, bit, equality and
  length. Finite tuple constructors, environment correspondence and
  actual selector closure instantiate previous finite-arity theorem.
  All bounded formulas have finite scope by proved syntactic induction;
  actual all-formula bounded absoluteness and all universal bounded
  truth descent, plus genuine generated comprehension retained by a
  finite term. No unbounded witness parameter inserted.
- ChoiceHullCountable.lean (3): independent Mathlib Encodable deriving
  instances for the actual NTerm/Formula/Term inductive syntax. Each
  represented carrier injects into countable literal Term by selecting
  one generating term, with injectivity proved by returning actual
  denotation. No abstract countability of semantic functions assumed.
- CanonicalChoiceHull.lean (3): instantiate ambient to the existing
  actual canonical V0 polynomial cut, numeric seed the actual
  nonstandard [i] and string seed canonical empty. The generated hull
  satisfies all literal V0 2-BASIC and comprehension axiom schemas and
  the actual proof calculus soundness. The generated bound differs
  from every standard numeral in its ambient image.
- CanonicalChoiceOmission.lean (2): decode each ordinary standard
  natural j as a term (default the empty seed). In actual ambient
  model form the bit opposite its string candidate's bit at standard
  numeral j. This external function of ordinary naturals is not named
  in the hull. Coordinate i takes the first i diagonal bits, then
  trims to canonical extent; resulting actual canonical quotient string
  has length ≤[i] and belongs to ambient canonical cut. At every
  standard numeral j its bit is literally the diagonal bit, by eventual
  i>j and trimming preservation. If any generated term denoted this
  string, take j=its actual Encodable code; decode returns the term,
  contradiction to opposite bit. Thus one genuine represented ambient
  string is omitted from the actual generated model, not an assumed
  type or omitted witness premise.

All axioms reports clean foundations only. Frozen SHA256:
- ChoiceHull.lean f06d8ea461bee9983aeb4859ad6de732270061c25fd2be198d2be2bfa419f604
- ChoiceHullCountable.lean b5fc6170259f2db051cae82f6bf9e8d908671ae22c8ff9e56ae3b3a573835684
- CanonicalChoiceHull.lean f34b032d9363744466d7febcc84b294658638528c1e5e7c97d68aae0182cdf4a
- CanonicalChoiceOmission.lean 24370c6851780d404a45ec6bf2411a0ac9d7b31c63633377ef7511d7626c930c

CHOICE_HULL_AXIOMS.txt, CHOICE_HULL_COUNTABLE_AXIOMS.txt,
CANONICAL_CHOICE_HULL_AXIOMS.txt and CANONICAL_CHOICE_OMISSION_AXIOMS.txt
record all theorem dependency outputs (the countable log begins EXIT:0).
Reproduce ChoiceHull with core Lean after NamedHullAbsoluteness import.
Countable, CanonicalChoiceHull and Omission with isolated pinned
Mathlib and previously compiled old canonical/proof modules; targeted
Mathlib/Tactic/DeriveEncodable.lean cache needed and successfully installed
from official v4.26.0, alongside Mathlib/Data/Set/Countable.lean.

## Exact limitation

The scalar/comprehension choices are unrestricted *external classical
choices* for finite bounded formulas of an actual ambient model. This
proves a genuine generated hull and exact bounded truth/omission, not the
polynomial-size fixed-depth named circuit classes of Papers I/III.
The diagonal is external and not described by an actual target native
trace formula with represented parameters; hence no complexity
independence theorem follows from this omission alone. It does not
assert SAT absoluteness or any TV0/PV1 model. The next essential step is
a concrete circuit/FP resource-restricted selector realization and a
uniform finite omission theorem for a specified actual hard family, with
compactness of the actual named vocabulary if that mechanism is used.
