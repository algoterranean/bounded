# Cycle 1055 – actual native verifier COMPLETE

The unrestricted original SAT certificate predicate is now native Lean-verified:
  PCMVerifyFull.verify : BRep verifyPair

This is the exact original PCMKernelClosure.verifyPair on the actual marked fields returned by the original pair parser. It does not substitute a marker-stripped verification problem. The checked C1054 preparation first validates both original inner markers (a malformed outer pair projects to two empty, unmarked words and so rejects), then rearranges literal payloads to 1^|a|0 a Fbody. Actual C1054 native loader and exact link are unchanged.

New modules:
- VerifyLexSemantics: the original raw parser's scan satisfies exact prefix reconstruction on every state and accepted raw word; accepting scan cannot fail its defensive encoding roundtrip. Four grammar states remember outside, inside, fresh unary name, and nonempty unary name, with exact equivalence to original raw parser scan on the appended physical terminal marker. scanMode_initial iff genuine encoded CNF.
- VerifyLexNative: actual finite 29-live-state native decision table, token phases compiled from genuine input reads, no work-tape contents other than unchanged zero. Every arbitrary raw formula body, including malformed token, illegal ordering, zero-stroke name, and partial final token, yields exact lexical verdict in at most |body|+2 physical input steps. Correct ordinary represented predicate uses the genuine quadratic clock.
- VerifyOverflow and VerifyOverflowCNF: actual physical sign/stroke/end run rejects a genuinely out-of-range name by blank assignment cell. Induction across prior fitting literal prefixes and prior clauses gives actual reject on arbitrary encoded formula with any overlong name, or earlier unsatisfied clause. Empty assignment/nonempty formula rejects whether its first clause is empty or has an overflowing name. Bounds remain linear in body size before the earlier constant/linear loader link.
- VerifyEncodedComplete: the already fixed actual C1054 degree-two native routine now exactly agrees with RawParser.verify on ALL genuinely encoded CNFs and arbitrary given assignment words (including empty, too-short, too-long, and unsatisfying).
- VerifyFull: native conjunction with the verified grammar guard prevents any malformed body acceptance; proved encoded completeness handles the remaining cases. Existing actual marker validation and genuine word/Boolean composition establish the original verifyPair native representation directly, without presupposing ordinary all-FP closure.
- Remaining1055: the literal PCM closure theorem now has exactly two explicit remaining programming/resource fields, permit and produce. All other fourteen named kernels implemented. PCM hypothesis and endpoint arithmetic-model proof remain separate; no unconditional or conditional independence theorem is newly claimed here.

Every listed source passed pinned Lean. All printed theorem axiom sets standard only, no sorryAx. Exact frozen source hashes and proof logs are listed separately.
