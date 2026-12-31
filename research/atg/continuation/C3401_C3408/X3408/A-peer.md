# X3408 independent A3401 review

Final 16 author source/log hashes verified. Independently reran actual
controls.py with byte-identical output: 972 decoded literal width rows,
3919 physical steps and metadata comparisons, 164 stroke writes, 871
rewinds, 9 malformed rejects.

Fresh source replays in isolated /tmp/x3408-a against exact retained
checked dependencies: StaticCert3401 6, StaticStep3401 4,
WidthMeta3401 2, WidthPrefix3401 2, WidthStroke3401 2. All 16 prints
standard Lean axioms only, zero axiom-free and no sorryAx. Fresh output
logs match the author summaries. WidthTable3401's exhaustive 324-row
finite decision theorem separately has one author-verified print;
independent replay was still running at the audit cutoff and is not
counted or hashed here. Thus 16 independently checked out of 17
author-verified.

Mathematical review: the actual wrappedRowsD static and dynamic cases
are disjoint at every static ordinal <2412. The packed row is not
assumed to equal a selected abstract instruction: staticPackedCert
derives the six trits and same-history destination rank bits from the
real historical packed code. staticSilentStep assumes a genuine full
search body, prior frame, actual scans, and explicit predicted
motion/write laws. It proves the next physical frame with same output
**length**, not arbitrary complete wrapper execution. WidthPrefix and
WidthStroke supply these motion/write laws for specified raw token
prefix bits and complete stroke100, respectively. The widthCellGrow
lemma is a pointwise max-run arithmetic identity for arbitrary PA
model naturals, not an iteration over all raw input bits. The author
note correctly distinguishes local transition rules from width-loop
termination, full history construction, SAT semantics and timing.
The standard fixture control confirms the full scan on its finite
test inputs only. No independence claim is warranted. No author
files changed; no scope flaw identified.
