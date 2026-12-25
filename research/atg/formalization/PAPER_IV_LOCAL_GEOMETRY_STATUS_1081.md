# Cycle 1081 — genuine compact tower representation vs independent flat output

## New exact contrast

For the SAME normalized tame F5 three-local projective-line family as
C1079–1080 (N=n+1 blocks), the complete flat point certificate requires
strictly more than 2^N stored bits. In contrast, a **named quadratic
tower descriptor** with explicit predecessor equations and coordinate
labels has polynomial bit length, and its literal existence is an
actual theorem of V0, hence TV0. This is not merely an informal encoding
size assertion: the literal descriptor sentence, its standard exact
semantics, its syntactic proof, genuine field interpretation, and the
nonproof of its implication to the original flat field sentence are all
checked in Lean.

The descriptor has six tagged relations and a deterministic standard
interpretation. It explicitly encodes the base generator label with
constant 2; a row for each stage i>0 stating its generator squares to
the generator with label i−1; separate labels for each of the two
projective-line numerator arrays, each (block i) naming generator
N−i; and separate constant-one labels for both pivot arrays. All
addresses are an actual polynomial pairing, no hidden exponential
number terms. Exact bit bound is

    B(n)=n^4+36n^3+449n²+2252n+3911.

This padded representation is not claimed minimal. For all n≥18,
B(n)<2^(n+1), hence this standard descriptor is strictly smaller than
every accepted full flat coefficient record of that instance.

## Modules and exact results

* **PaperIVLocalTower1081.lean**: actual stage field j is the genuine
  irreducible quotient F5[T]/(T^(2^j)−2). Its cardinality is 5^(2^j)
  and root satisfies the actual power equation; stage 0 generator is 2.
  Construct an actual algebra embedding from stage j into stage j+1,
  mapping the previous generator to the square of the next. The
  relative field dimension is exactly two (proved from actual finite
  cardinal and finrank). The previous generator has no square root in
  its own field by the exact valuation degree theorem, so the relative
  polynomial T²−generator_j is genuinely irreducible.
* **PaperIVLocalRelative1081.lean**: actual quotient by this irreducible
  quadratic over the previous stage has exact same finite cardinal as
  the next stage. Its root maps to the next generator; injectivity plus
  cardinal equality gives an actual algebra equivalence over the
  previous field. Thus each descriptor's quadratic instruction is
  literally realized by a genuine degree-two field adjunction.
* **PaperIVLocalDescriptor1081.lean**: actual bounded bit-formula for the
  six tagged relations, exact bit-pattern standard semantics via
  canonical model evaluation, injective polynomial address, explicit
  polynomial bound, and standard body equivalence. SymbolicSentence
  is literally the universal closure of a bounded comprehension
  instance. **symbolic_V0_proved** and **symbolic_TV0_proved** are
  actual syntactic derivations, not just standard/model truth. Both
  are independent of any added Lean axioms. A deduction from
  SymbolicSentence to the old FieldSentence in V0 or TV0 would yield
  its disproved positive provability; **symbolic_not_flat_V0** and
  **symbolic_not_flat_TV0** prove the two nonimplications.
* **PaperIVLocalTowerPoint1081.lean**: actual named generators in the
  final common field, embeddings from every stage into final;
  compatibility of consecutive stage embeddings; the corresponding
  original homogeneous point satisfies every duplicate equality,
  every ternary row and the final row. **descriptor_geometry** proves
  all checked descriptor bits have exact tag semantics, including real
  square equations and coordinate-generator labels. The field and
  coordinate interpretations are genuine ordinary algebra, not
  an uninterpreted symbolic root.
* **PaperIVLocalContrast1081.lean**: the standard literal descriptor
  exists; for each n≥18 its padded length is smaller than every
  accepted actual flat point record, even the weaker possibly
  reducible-quotient checker. More strongly, in the SAME actual
  nonstandard polynomial-length cut, on the SAME actual inputCut
  used in C1079, the literal compact descriptor exists by the V0
  axiom, whereas no represented complete flat point record exists.
  The literal total compact sentence is true, total flat field
  sentence false, in that same model.
* **PaperIVLocalBinaryContrast1081.lean**: exact compiled one-sort
  binary descriptor is true in both the actual standard and retained
  binary-length-cut models. Its implication to the exact compiled flat
  field sentence is unprovable under ExtendedProvable and RichProvable
  (the true universal term-bounded formed binary PV envelope). This
  is a semantic compiler bridge/nonimplication, NOT a new syntactic
  proof of the binary descriptor totality itself.

## Important scope

The V0 proof concerns the explicit compact SYMBOLIC DESCRIPTOR existence,
not an internal theorem that arbitrary algebraic expressions have
polynomial-size verified field arithmetic, not internal field existence
in a weak model, and not the flat independent point-existence sentence.
The interpretation of the descriptor into genuine field adjunctions and
ordinary projective coordinates is checked STANDARD algebra, for this
fixed known family. A weak model can have the descriptor and lack the
complete flattened field/point coefficient strings. We therefore prove
a precise representation contrast; the flat independence does not
automatically transfer to this alternative representation. We do not
claim a compact irreducibility checker for arbitrary tower coefficients,
a polynomially balanced arbitrary geometric search relation, complex
approximate PRODSAT, or P vs NP. The stage field degree still grows
exponentially; only its named successive-degree description stays
polynomial. This complements PI977's prior balanced tower-cost formulas
and earlier classical algebraic quotient/irreducibility facts rather
than claiming novelty for those facts. Z944's polynomial-size matrix
powering witness thresholds remain a separate research route.
