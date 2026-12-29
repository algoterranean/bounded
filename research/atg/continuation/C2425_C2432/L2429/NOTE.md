# L2429 — Exact historical grammar Cook compilation and canonical witness width

## Verified kernel

HistoricalCookCNF.lean imports the actual archived PaperII module (not an
alternate SAT definition). It lowers arbitrary Fin-indexed nonempty-width
3CNF into the original unary-name raw token grammar. The highest allowed
variable is padded by one tautologous clause, ensuring exact verifier
assignment width n+1 even when some gate variables are otherwise unused.
No extra witness variable or satisfying assignment is introduced.

The source proves (1) width equality; (2) literal/assignment meaning;
(3) padding always satisfies; (4) truth equivalence for actual finite
clauses; (5) marked RawParser.verify equivalence; (6–7) finite bitvector
inverse; (8) decode of every accepted raw assignment, not just assignments
produced by a forward witness extension map; (9) exact contiguous original
witness slice, dropping the chart bit and taking d bits; (10) explicit
historical physical CNF length bound (m+1)*(3*(3*(n+1)+6)+6)+1.
All ten replay with Lean 4.26, standard logical axioms only.

StrictWidth.lean imports the actual archived formed binary PV definitions.
It implements the standard Boolean evaluation of every finite formed
OpenFormula syntax, tests y <= t(x) and the exact matrix, and proves
correctness of the Boolean check. It also proves fixed-width little-endian
padding and decoding, and equivalence between ordinary bounded witness
existence and existence of a fixed-width bit mask accepted by the check.
A uniform polynomial envelope is calculated by syntax recursion on
the actual Code/Term definitions; the notation recursion case uses its
literal output cap, not an unsupported assumption about execution time.
This controls certificate bit length and output size; it does not claim a
physical runtime compiler for formed terms merely from size bounds.
All eight StrictWidth declarations replay with Lean 4.26 and standard logical axioms only. See lean-strict-width.log.

## Exact archive-native composition drafts (unreplayed)

NativeClockCook.lean links the existing Paper IV verified fixed-clock PNP
single-tape verifier -> local tableau circuit -> typed 3CNF to the historical
raw parser via the new lowering. It supplies forward existence using the
archived actual unique circuit extension, and reverse witness extraction from
every accepted assignment via witnessSlice. The existing archived native
clock/compiler facts are PaperIVNativeCoordinate1089 (compiled, verified gate
bound), PaperIVVerifierTyped1089 (verifier_compiled_exact), and
PaperIVCountingEquiv1088 (extend_satisfies, satisfying_restrict). The same
actual PNP verifier, width and clock are retained.

CookPhysicalDecoder.lean supplies the proposed concrete word-routine
implementation of the witness decoder: drop one bit via the native splitter,
take the represented unary certificate width, trim zero padding. Source
representation is via actual standard WRep composition, and saturation of
the canonical output word to its decoded binary natural's bits. Thus the
decoder, including the syntax-derived polynomial unary width, is reduced to existing exact physical kernels rather than invoking
a hypothetical arbitrary FP witness name.

Both integration files were submitted to Lean but fail before elaboration at
missing dependency oleans. They are source drafts only, not counted among
checked declarations. The original StrictCook interface for I4/U3 is NOT
fully discharged. Two concrete outstanding implementation links are:
(1) the uniform fixed conventional clocked verifier realizing strictCheck
for every fixed formed term/matrix with parameter tuple packaging, and
(2) the physical ordinary native WRep formula generator for the compiled
circuit's historical unary-token encoding (the archived PaperIV pass
compiler provides polynomial measured cost for a different raw format,
not a WRep machine emitting the historical grammar).

For the stronger NP=coNP result, selecting external ordinary complement
verifiers is a further mathematical step. Neither a true complexity
collapse nor a desired model agreement is assumed by any checked theorem.
No archive edits, commit or push.
