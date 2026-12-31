# D3428 — actual physical first-terminal output and checked positive receipt

SearchReadback3428 reads the actual one-hot output length l from the
physical .search row, requires l≤T, and gives a marked numeric v of
length l+1 with high marker and every payload bit equal to the actual
sOutBit lane. It is a complete readback, not a chosen prefix or a
separate existential satisfying assignment. The theorem derives l≤i
from actual row shape. Existence uses the previous literal PA bit
comprehension on actual physical output addresses. Uniqueness uses
actual PA numerical bit extensionality at length l+1 (including the
high marker), plus uniqueness of the actual length indicator.
firstSearchReadback3428 obtains the unique marked output from a valid
literal firstSearchRecord3420 of either sign.

ReadbackTransport3428 shows that a given marked word is preserved
exactly when the original numeric history is clipped to its first
terminal and all retained bits mapped to the smaller geometry. The
same word is also preserved during any arbitrary internal padded
terminal duration in the same original history, by literal whole-row
freeze persistence. firstChoicePayload3428 returns either all live or
the actual positive first terminal index (not necessarily YES), genuine
cropped first-record history, and one exact marked output readback of
both original first-terminal row and cropped final row. ReadbackUnique3428
uses actual cross-horizon determinism to prove same code and marked
input (same valid q,b,n) has unique first elapsed index, sign, output
length and numeric marked output word among its genuine first records.

ReadbackSyntax3428 is an actual literal DFormula compilation, free
environment q,b,n,T,e,W,F,l,v. The output length term is the historical
sOutLen arithmetic address; the payload term is the original sBitT.
The exact semantics of positiveSearchReceiptD3428 is
firstSearchRecord3420 true AND actual complete terminal readback v
AND independently checked original rawCheckD(F,v). The original
Boolean checker graph is compiled by trueChecker3157 and the actual
rawCheckD calling convention, not assumed equivalent to SAT or
given an abstract output oracle. An arbitrary malicious code with
YES and a wrong output is not accepted. A negative terminal sign
does not certify UNSAT by this positive search receipt.

Native controls serialize/parse 180 actual native search first records
over six raw formulas, including empty and contradictory raw formula,
actual silent/false/true output and both terminal signs. All 180
first/padded readbacks agree, 408 payload bits, 84 trailing-zero outputs
preserved as marked words. Six signed genuine valid outputs accepted,
84 invalid YES rejected, 90 NO rejected, and 50 attempted alternative
genuine satisfying-word substitutions rejected by exact readback.
Finite controls do not prove general wrapper execution correctness.

No claim of termination of arbitrary search code or W_e, universal
positive runtime, ordinary D equivalence, or new independence.

The optional conditional greedy proof uses the exact prior Z3323
PAPrefix3323 source (SHA256
aed555933ae6012440600f1bee7573f57fbe5a45f7a0d29837e9284772821e34),
replayed freshly into PAPrefix3323.olean, and the old five prints are
not counted here. The retained dependency object is included in the
object cache only for reproducibility; it is not a new theorem.

Success3428 final four principal proofs verified. positiveSearchReceiptSound
implies actual OrdinarySatI, and positiveReceiptFunctional prevents
a substitute valid witness from being treated as the same receipt.
positiveReceiptClip3428 takes a genuine full padded history with actual
YES at its end, its complete output readback and independent old
Val, and yields the literal positive first-terminal receipt with the
SAME marked word and exact smaller crop. The proof compares terminal
suffix bits and unique output to rule out a prior NO or another word.
positiveReceiptGreedy3428 gives the genuine conditional correctness
bridge: if actual emitted bits satisfy the semantic zero-child rule
for the very same returned marked word and the actual common Val
width and SAT premise hold, old greedy_marked_endpoint3323 proves
its old raw Val. These are explicit source correctness hypotheses,
not automatically derived from terminal YES or syntactic code legality.

Final: 23 new principal Lean checks (0 free, no sorryAx), five new
modules. Prior PAPrefix3323 five independently replayed declarations
excluded. Replay from repo root:
bash research/atg/continuation/C3425_C3432/D3428/replay.sh ReadPayload3428 ReadbackTransport3428 ReadbackSyntax3428 ReadbackUnique3428 Success3428
python research/atg/continuation/C3425_C3432/D3428/controls.py
