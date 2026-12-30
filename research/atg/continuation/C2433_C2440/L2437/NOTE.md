# L2437 — Physical conventional/native query and formed checker bridge

## Checked declarations: 14

* WordQueryReconstruction.lean: Three Lean-checked theorems, showing exact
  full word reconstruction from a polynomial count of two Boolean bit
  queries. One asks whether the output position exists, the second its bit
  value. This preserves arbitrary trailing zero bits and malformed inputs.
* FixedClockMachine.lean: Four checked theorems over actual PNP TM definitions.
  A polynomial-time conventional decision machine is an exact fixed-width
  clocked verifier on the archive's true self-delimiting input/certificate
  format, with the usual halting freeze. One theorem is axiom-free.
* PolynomialPack.lean: Four checked theorems, converting the syntax-derived
  polynomial expression L2429 into the actual PNP polynomial object,
  bounding each component by the actual historical ConePack encoding
  length, and deriving the uniform fixed certificate width of any
  formed bounded numerical witness.
* HistoricalRowCheck.lean: Three checked theorems, equating actual unary
  row-range emission, the exact last-variable width padding, and genuine
  RawParser.verify. This proves exactly one historical marker is affixed
  when emitting the raw clause stream for the original SAT hull.

All these four modules replayed with Lean 4.26 and the already available
archival dependencies; only standard logical axioms appear. Source and
logs are retained; build artifacts are outside the research source.

## Archive-native implementation drafts (not replayed)

ConventionalWordBridge.lean generalizes the exact old reverse physical
machine from SAT to arbitrary ordinary polynomial-time PNP Boolean
decision predicates, then constructs one actual WRep word-producing
machine from two P query deciders: use the archive's native
PCMParamTable.table on the explicit unary polynomial cap and concatenate
the real one-bit/empty row streams. Thus physical word production is
reduced to ordinary P decision-machine construction rather than a new
assumption of WRep for a chosen Cook function.

PhysicalFormedVerifier.lean builds the fixed checker from literal formed
Code syntax via BinaryCNCompiler1071.code_compile (actual_mul,
actual_notation), SourceUniformFormation.code_uniform
(SourceCNComplete.nativeKernels), literal self-delimiting native prefix
and suffix projection, canonical binary trim, exact env framing, and
the generic native-to-conventional total-decision transfer.
The checker receives the free numeric parameters as canonical encodeEnv
and an independent little-endian padded certificate suffix, prepended to
the environment in precisely the order required by G2436's checker term q.
No target satisfaction, model agreement, or arbitrary compiler is
assumed. It handles equality of formed checker output to 1, not an
unstated Boolean-output promise.

NativeHistoricalRenderer.lean builds actual WRep unary literal renderer
through existing native table scan (n+1 stroke tokens), a real Boolean
sign gate, exact 3-literal row concatenation, and final raw formula
stream. It consumes ordinary represented row packet generators and an
explicit cap, making physical serialization a separate, concrete
operation. It emits the *unmarked* formula, since rawV appends the
historical marker itself.

The three draft files were submitted to Lean, which stops before
elaboration at missing archive import oleans. They are not formally
verified and are excluded from the checked theorem count. No sorry or
axiom declarations introduced.

## Remaining exact interface

G2436's verified bounded checker is now a single fixed formed Term and
a fixed formed bound. Our physical checker draft can consume that term
as .compose q. Need (1) the actual conventional bit-query machines for
the historical Cook formula and satisfying-assignment extension, or
equivalently formed-code generators for all their local tableau rows
and gate valuation; (2) explicit decoder and witness lift representation
in the actual model. L2429 supplies exact mathematical lowering and
substring projection but not uniform physical query-generation or
full-circuit valuation production. This remaining obligation is not
the high-level FixedCook premise in disguise; its computational
subproblem is to generate each physical query/answer record by actual
fixed finite code, with standard numerical semantics.

Important: G2428.fullG is *not* all polynomial bit-size functions. Its
CoreRep consists of seed, arbitrary polynomial-magnitude advice, and
formed numerical operations. A mere polynomial output bound, or even
WRep without a formed-code representation bridge, does not insert the
query/answer into that carrier. A2438's ongoing actual formed TM
simulation and marked-word encoding could bridge standard P bit
queries, if a formed output-bit table and composition proof completes
the required query/lift/project realizers. This preserves the exact
logical scope of G2436.FixedCook. No seven-result completion claim.
No archive modifications, commits or pushes.
