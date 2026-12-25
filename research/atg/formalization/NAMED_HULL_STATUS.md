# Named-hull bounded absoluteness (Loop second pass)

The new independent module `NamedHullAbsoluteness.lean` imports the already
checked `TwoSortedSemantics.lean`; no owner's paper module was edited.
It replaces the overly strong number-initial embedding hypothesis in the
earlier scaffold by the actual type of bounded witness closure used in the
Paper I and III term-hull arguments. The result is semantic, not yet a formal
proof in V0 or a construction of a circuit hull.

## Seven checked theorems

1. `HullEmbedding.push_image`: binder image commutes with de Bruijn push.
2. `HullEmbedding.term_preservation`: all represented primitive numeric
   terms are preserved by an injective two-sorted structure embedding.
3. `HullEmbedding.named_selector_closure`: for each finite scoped bounded
   existential matrix, an explicitly supplied *ambient scalar function* of
   its finite free tuple with its conditional witness equation, and closure
   of the embedded image under that function, suffice to retain its witness.
   Function inputs are exactly finite numeric and string tuples; harmless
   defaults outside scope are not additional advice. The theorem does not
   construct functions or assert circuit realizability.
4. `HullEmbedding.finite_selector_suffices`: formula locality lifts that
   finite-arity closure condition to arbitrary environments of finite scoped
   formulas. It cannot introduce an unrepresented infinitely long input.
5. `HullEmbedding.bounded_absoluteness`: a structural induction over the
   literal shared old-language pure bounded-number syntax; both directions.
   For existential number witnesses, ambient success retains a witness in
   the source by closure. For ambient failures of a universal bounded
   number matrix, apply closure to the corresponding bounded existential
   negation and contradict its source truth using the inductive hypothesis.
   No number-initiality or ambient string witness preservation assumed.
6. `HullEmbedding.universal_descent`: universal closures of scoped
   bounded-number matrices descend from ambient to embedded model.
7. `HullEmbedding.comprehension_descent`: if the ambient bounded
   comprehension string is explicitly represented, its supplied length
   upper bound and local bit equations descend. Closure under chosen
   comprehension functions is a separate requirement.

All seven `#print axioms` reports in `NAMED_HULL_AXIOMS.txt` are only
`propext`, `Quot.sound`, `Classical.choice` or subsets thereof. No
`sorryAx`, custom axiom, or imported historical admitted theorem. The
file is a standalone extension of the shared first pass.

- Lean 4.26.0, commit d8204c9fd894f91bbb2cdfec5912ec8196fd8562.
- Source SHA256: 72d73c277b40db141bf73597d5765a3d3eeafe9a2407ef10afd6801837b20f7f.
- Axiom report SHA256: e3604b33228d14d7ae12ad0d75075bd16ef326dd569426a3cc3826abd4e8d1b6.
- Compilation: exit zero without warnings.

Reproduction from this directory:

```sh
export PATH=/workspace/scratch/b5b7365c2bdb/.local/toolchains/lean-4.26.0-linux/bin:$PATH
d=$(mktemp -d)
lean -o "$d/TwoSortedSemantics.olean" TwoSortedSemantics.lean
LEAN_PATH="$d" lean NamedHullAbsoluteness.lean
```

## Remaining exact obligations

- Extend the syntax to actual finite-arity named number/string function
  terms and prove substitution/locality/preservation for those terms. The
  current old syntax treats only primitive arithmetic, string length, bit,
  equality and bounded number quantifiers. The paper closes its entire named
  signature, not just old formulas.
- Construct the actual countable named signature by stages. Prove that the
  term-generated image is closed under each named selector/comprehension
  function; prove its checked ambient identities are first-order formulas
  transferred to the ambient elementary extension.
- Instantiate the ambient scalar functions as the actual bounded least
  witness circuit families and comprehension circuits. Prove polynomial
  unary budget bounds, charged wire size, constant depth and the relevant
  per-family gate fan-in closure. This is mathematical work, not a theorem
  that follows from the selector interface.
- Literal V0 basic, comprehension and bounded induction axiom schemas and
  proof calculus; model preservation and soundness. The present
  comprehension theorem concerns a supplied ambient witness and explicit
  bit/length equations. A full axiom proof additionally uses the actual
  strict-bit and extensionality conventions.
- Actual hard term omissions, finite satisfiability and compactness, and
  the native prefix witnesses and terminal-checking formulas remain separate.
  This theorem does not make SAT or unbounded string quantifiers absolute.
