# C1091 actual PNP native header scan, selected-weight update and literal word traversal

Eight new source modules independently compiled with pinned Lean 4.26.0; 38 theorems, 22 definitions. The actual machine semantics are imported from the original PNP.TM.Execution. All printed theorem axioms are among propext/Classical.choice/Quot.sound (or none). No sorry/admit.

1. PaperIVPhysicalHeader1091 and PaperIVPhysicalHeaderExact1091: a single 3-state literal machine starts at ordinary binary raw input; each of the first three unary separators is overwritten with a physical mark, and the unary tally cells remain unchanged. Exact cursor and untouched payload from the three successful C1087 readUnary calls, with N+k+s+3 physical steps. Exact state at universal L+1 clock accepts iff at least three zero delimiters occur, otherwise rejects. This verifies only header presence, not payload validity.
2. PaperIVPhysicalMasked1091, PaperIVPhysicalMaskedUpdate1091, PaperIVPhysicalMaskedNumeric1091: One 21-state machine physically reads a single actual binary selector and consumes that selector into a physical blank boundary, then either adds the two equally wide prepared register lanes or preserves the accumulator. Forward pass 3w+2 transitions with literal carry. The actual seq composition with 6-state C1090 reset consumes 6w+4 transitions and updates the accumulator in place, with all weight cells unchanged. Native numerical update under no overflow, and exact one-step sumPass crosswalk. Must receive prepared triples; no arbitrary full-query multi-weight loop yet.
3. PaperIVPhysicalWord1091, PaperIVPhysicalWordStep1091, PaperIVPhysicalWordMany1091: actual fixed 10-state cursor machine on marked unary tally and literal binary payload. A physical debit changes one remaining unary tally 1 to 0, swaps the next payload bit with its cursor, preserves all payload bits and tape prefix, and returns to running start at advanced cursor. Each step costs 2*processed length+2*used tally count+7. Arbitrary-prefix exact iterate; n selected payload bits moved to left of cursor and complete tally marked, with n(4n+7) physical transitions upper bound from empty prefix. This is the running cursor after exact extraction, not a completed accepting raw parser. The terminal zero-tally acceptance sweep and premature exhaustion reject theorem, literal full-query assembly and variable weight sequence remain to be formally linked.

No general native full-query polynomial-clock verifier/certificate class claim follows yet. C1090 bit-pass exactness remains separately verified. No physical simulation based on an opaque nat arithmetic operation is used in these local native lemmas.

## Frozen exact source SHA-256
8b8a419f32db5d99bb9383afa57d36f7b1b61eebc7d6090b6280eb7d5eb54171  PaperIVPhysicalHeader1091.lean
6f67ec14836f177f8abf31d1678d8a42321a95f7258545c15e0a652a9483de46  PaperIVPhysicalHeaderExact1091.lean
aeb1ca6dbdc3d98eb095af1e5bed4c07ea1ad956c481028f2cacef8519097b54  PaperIVPhysicalMasked1091.lean
22ea7d556779bdd717c17cd6f9e438a30d8b9c3b56b81eed127a3ae54f5e58ae  PaperIVPhysicalMaskedUpdate1091.lean
c517a895c5772742b99b6248745571c84fbb8b3c8d4cd6579deb0124936ac8a0  PaperIVPhysicalMaskedNumeric1091.lean
7b97a85f29518ea55828d908c0dbcab3fd9c5e2d16011ba8a019a0ff619c8472  PaperIVPhysicalWord1091.lean
71c8d2838dd979b4770c8ee35ec61b564194b9295f50598226a6d351264b320c  PaperIVPhysicalWordStep1091.lean
bbe229ea5e18433419ea92f4ee899ffcfd936c720601d33eec91d9fd6116b223  PaperIVPhysicalWordMany1091.lean
