# A2446 final native addendum — same-U IO-US T2 assembly

The previously explicitly pending IOUST2Assembly2446 draft has now been superseded by this checked module. It imports the actual same-U source-model construction IOUSActualModel2445, the exact historical PCM terminal transfer PaperIIExactPCM2442, and the fully checked ordinary NP=coNP and native T2 assembly in ActualStrictT2Assembly2446.

Both endpoint statements compile in Lean 4.26.0:

* U3_ious_compiled: IO-US + conventional NP=coNP + GeneralStrictCompiler implies nonprovability of the exact historical negative binary SAT sentence in T2PlusExtra.
* I4_ious_compiled: the same three hypotheses plus conventional P≠NP imply independence of the exact same sentence in T2PlusExtra.

The only remaining implementation hypothesis is GeneralStrictCompiler, an exact finite standard formed-matrix-to-native-SAT reduction with represented witness projection; it is not yet a proved general compiler. It does not assume target sentence truth or a model of the target theory. Consequently the complete manuscript theorems with only their published complexity assumptions are not yet established in Lean. Actual same-U ambient agreement, old terminal truth, ordinary NP=coNP conversion, both verifier compilation directions, full bounded elementarity, and the native bounded induction/model transfer all now appear through verified imports rather than extra premises.

Both printed axiom dependencies contain only propext, Classical.choice, Quot.sound. No sorryAx or custom axioms. This addendum adds two named theorems and two axiom checks and leaves the previous sealed A2446 manifest unchanged.

Replay with ./check.sh -o IOUST2Assembly2446.olean IOUST2Assembly2446.lean after the exact L2445 and D2442 module builds. Verification log: ious-t2.log. No archive edits, commits or pushes.
