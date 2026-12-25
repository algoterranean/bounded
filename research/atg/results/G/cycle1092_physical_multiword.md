# Cycle 1092: actual fixed native multiword parser on prepared counted tape

11 new compiled source modules; 39 theorems, 18 definitions. Kernel axiom prints standard propext/Classical.choice/Quot.sound only, no sorry/admit. Existing sources unmodified.

## Exact machine results and input contract

- PaperIVPhysicalWordTerminal1092 / PaperIVPhysicalWordReject1092: the original 10-state physical variable-width cursor machine now has an actual accepting halt on successful extraction, preserving the exact tape, and an actual rejecting halt when insufficient payload reaches the read state. Native successful width k extraction at ≤(k+1)(4k+8) steps. The general running invariant and exact arbitrary already-processed prefix extraction are in PaperIVPhysicalWordRunning1092.
- PaperIVPhysicalMultiwordReset1092 / Exact1092 / Last1092: new 12-state actual native row controller. Following cursor extraction it traverses the actual old payload without changing any bits, physically debits a unary row-count unit (writes 0 over a 1), and restores the width tally from zeros to ones on nonfinal rows. On last row it moves right of the cursor and accepts only on an actual blank, rejects trailing bits.
- PaperIVPhysicalMultiwordBody1092 / Loop1092: actual seq wordMachine rowReset and loop_with_exit .blank, single 22-state machine independent of count and width. No hidden copying, no natural-number register, no per-input compiled table. Every row boundary uses the same local row routine. Exact acceptance at the actual blank, preserving every payload bit, through arbitrarily many rows.
- PaperIVPhysicalMultiwordBound1092: row_loop_polynomial proves actual physical acceptance and exact final tape within 100*(n*k+n+k+4)^3 actual PNP transitions, for any nonempty row list of n equally-wide k-bit words. This is polynomial in unary-tally/actual-payload input size. No restriction k>0.
- PaperIVPhysicalMultiwordTrailing1092 / TrailingMany1092: row_loop_trailing_polynomial gives rejecting actual machine execution on every nonempty extra raw binary tail following n complete width-k words, at the same bound (stronger than simply charging extra tail length). No premature exit: good word stage cannot hit blank start because that would reject contrary to the proved word accept; row reset stage has disjoint control states.

Prepared tape contract: left-to-right arbitrary preserved left prefix, mark, n actual unary one symbols (n≥1), mark, k actual unary one symbols, mark, cursor mark, raw concatenated payload. Initial head on cursor mark, right tape raw binary payload. In Lean rowStart L n 0 k [] raw, where L is the native left-side prefix (nearest cell first). Final tape has unary row-count tally all zeros, width tally consumed to zeros, then unchanged raw payload with cursor at end, head on the actual next blank. More explicitly lastTape L (n-1) k (flatMap id rows) [].

Important boundary: ordinary raw C1088 serialization to this prepared tape is not yet compiled. This is an actual native prepared-layout parser, **not** the full raw coordinate verifier. Single-word short rejection is formalized but propagation of arbitrary underlength into the full row loop remains open. Multi-weight weighted-sum loop and integration with C1091 actual single masked update remain separate. No conventional native verifier class transfer from this module alone.

## Frozen SHA-256
2705d65c7268039db369a20b7f165fba6ecc845bd4361d7a417074fe4f12296a  PaperIVPhysicalWordTerminal1092.lean
5a0a189f1066f86570f52f50b894a59f4bd3c7e7d4f5b49fa1217d733eae612f  PaperIVPhysicalWordReject1092.lean
0642b0266a354d2bb7209ccd87c2fb0c0da1e88be24b8a0a9a52a220973f8bcb  PaperIVPhysicalMultiwordReset1092.lean
a80b35b17a0ec8e2b164d5b01e567a2497418653a7364fd7b0d0a75a48412a10  PaperIVPhysicalMultiwordExact1092.lean
5f9d98944254c76274adb077e4dce637c7a9824ed45f4f31cc03b1c171185925  PaperIVPhysicalMultiwordLast1092.lean
1b1de839b1dc967eb41129d6845352b4eb031895511144a33c213cbfebdefba0  PaperIVPhysicalWordRunning1092.lean
062ebe47dbf1873ae56f0683a1ccee683256b0790c7f69da9bd0056bb7c83062  PaperIVPhysicalMultiwordBody1092.lean
10e089399df74bb080d50100abb72cf6ea567584eab134d7d5c527303e4e83d8  PaperIVPhysicalMultiwordLoop1092.lean
31ad0422b2430bf38716dcd6c7636ed42281cd60c7cf8d139f1167a82ce4b211  PaperIVPhysicalMultiwordBound1092.lean
87612d64ef616256cf6d4a5cf855c52241c751bbc4c617e47ee090788392d4e2  PaperIVPhysicalMultiwordTrailing1092.lean
94775f101647f5d9380bdb9c0ced17f72afd2873399a86907973bf5823ec0626  PaperIVPhysicalMultiwordTrailingMany1092.lean
