# Cycle 1061: native rank bits and full actual marked code parsing/table

Eight exact owner modules compile clean in pinned Lean 4.26.0; 51 checked theorem declarations, no sorryAx; cumulative owner count 1544. Prior verified modules unchanged. Audit355 notified for replay.

- PCMReverseWord (6): actual reverse bit via exact dynamic slice and actual native parameter-preserving bounded table, including empty-word control, exact unconditional reverseWord=x.reverse. WRep conditional on generic PTable, now independently discharged by actual permit table compiler.
- PCMRankWord (10): exact positive ordinal binary digits and zero case; ordinary native width padding, exact value and length, unique fixed-width big-endian representation. padded_rep takes only PTable; padded_beBits gives literal beBits for every represented unary ordinal below 2^width. Search758 received exact APIs for rank table.
- PCMCodeCap (7): actual canonical q+1 binary cap from original marked code header's unary q, uses original ordinal and true prefix; exact width/value, actual cap WRep and full code validity representative using only PTable.
- PCMCodeParseFull (2): discharges PTable via PCMPermitTableFull.table. Actual native ordinary parseMarked.isSome for arbitrary physical word, with no residual cap or table premise. Exact malformed header, marker, body length and all row legality from C1060 parse_iff.
- PCMCodeTable (5): actual native list of code row records generated from supplied marked machine code and dynamic dimensions. rows_rep unconditional. rows_exact for each successfully parsed C yields exact encode(C.rows.map(codeRecord C.q)), with no supplied code table oracle. Does not claim trace/event semantics by itself.

- PCMRowsInputCore (11): actual field projection and normalizing clock word by its literal length, exact dataOf for valid original parsed code and marked input without a unary time assumption, and exact rawDataOf with explicit unary time premise.
- PCMRowsInput (4): actual complete native global trace context repacked from original physical [E,F,encoded certificate], including independently generated expected rank rows, actual code table, normalized time, and literal trace. Exact context equals original ctx definition for every genuine parsed code and marked input.
- PCMCertificateDataNative (6): axiom-free input/dataOf definitional identity to actual root certificate frontend; checked exact data/context bridge and fully proved DataExact interface (including alias in PCMCertificateNative namespace), available for final assembly.

Remaining literal permit event semantics and source/theory adequacy separate. No proof of original independence or derivation of PCM from P!=NP claimed.

Exact SHA-256:
ebb0537886e3db06f77c1f5a685ea1c188b06adb263f9334972e82b6852a99ac  PaperIIPCMReverseWord.lean
b05d24539b93fa44cf63be6b28414c66c7dab9bb3bb523407dbac9466c9b8251  PaperIIPCMRankWord.lean
6b09093e00a30e9b5f824c68497779726b64a83af3ef18a2e060d3fe3de994be  PaperIIPCMCodeCap.lean
9f21ce4bc78a0ca7974070687edcac49cc6dd0a42b9d6c09ebfc001f76772efc  PaperIIPCMCodeParseFull.lean
f695ae78042f42e765a14325a1b430a34d12a7b12d39313015801f02fd9f3ced  PaperIIPCMCodeTable.lean
94bcfb7dd4bb0846da1a2866834fc618f7896c6230d6a0c5bbd9bf80e4498dcd  PaperIIPCMRowsInputCore.lean
01906fefc7fd3e9f2770dfba8e13a3f8ff74eaba38168b4bf71508727d33afc7  PaperIIPCMRowsInput.lean
e9b6b3c780687ad9d9bca59f2ad41798793d7bea9c882f5040a2826103882b66  PaperIIPCMCertificateDataNative.lean
