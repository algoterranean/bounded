# C1092 native binary decoder, physical packing, and raw arithmetic

Eight new modules, 60 named declarations, owner checked Lean 4.26, no prior source modified.
- PaperIVTokenMachine1092 (10): literal native 23-state PNP machine; binary pair coding 00→zero,01→one,11→mark. Actual ordinary binary initConfig; boundaries created by finite control, with a blank isolation gap between raw input and output, so emitted marks cannot be mistaken for the raw boundary. Two invalid pair cases checked.
- PaperIVTokenScans1092 (12): exact physical initialization, forward and reverse sweeps, actual output boundary handling. Setup 2L+6 transitions for L binary input bits.
- PaperIVTokenRound1092 (5): erase actual two-bit token, navigate the residual raw tape, append decoded symbol, return to true left mark. Exact physical round clock.
- PaperIVTokenExact1092 (7): actual decoder on N well-formed tokens executes exactly 5N²+12N+9 physical transitions with literal contiguous token output, no preceding terminal state. Head located at first output symbol, retained source prefix exact.
- PaperIVTokenChain1092 (9): exact PNP seq handoff to arbitrary native next machine; 44-state decoder+packer and 54-state decoder+packer+adder/comparator actual native machines from ordinary binary initial register input. Complete arithmetic pipeline physically creates delimiters and interleaved rows. Clock <=12L²+25L+13 in actual encoded binary length. No assumed packing or hidden tape re-encoding.
- PaperIVTokenReadback1092 (4): actual output cells decoded after dropping known literal preserved left prefix, final physical head carry, exact numeric addition and no-overflow theorem.
- PaperIVTokenRawRound1092 (5): decoder-round proof for arbitrary raw residual tails, not just well-formed tokens.
- PaperIVTokenReject1092 (8): complete raw binary token classification (valid stream or first malformed pair / odd residual); actual prefix execution, rejection of all malformed token strings, actual halting bound 7L²+12L+9 for every binary string. No hidden token parser correctness assumption.

Scope: input is explicit tokenized raw binary register encoding, not C1088's whole coordinate-query encoding. Full raw C1088 query header parsing and register orchestration must still be attached to this exact native pipeline; no claim of complete native coordinate checker or class-hardness bridge yet. Decoder rejects malformed token syntax, not every syntactically valid but semantically malformed field layout; complete binary arithmetic correctness is for the displayed registerInput x y with equal widths.
