# L2461 — actual native residual-OR generator for the BRCP verifier

The earlier proposed scalar ESNL hull shortcut was evaluated against the archived physical scalar model. The old ActualPCMModel1070.actual_pcm_model uses PCMLiteralLanes1066.literal_lane_lcc with the actual fixed-r literalNeg = sourceLane gate, ultimately built from the PCM partial computable count modulus (NegativeFacts). Arbitrary BRCP GlobalSafety/receipt correctness does not furnish this modulus, nor acceptance by the fixed historical gate. The scalar shortcut therefore does not establish the manuscript's BRCP result alone. No extra PCM or IO-US assumption is introduced to bypass this.

The alternative native batch checker now has a fully actual residual renderer:

- RawGuard2461: exact physical historical token parser alignment (blocks of three bits), numeric slice, actual formed guard insertion at every clause opening, including empty formulas/clauses.
- DisjRaw2461, WidthRaw2461, WidthFormed2461, FullDisj2461: exact two-branch Selector.disj. Unary variable width is computed by a paid formed loop tracking longest stroke run; no oracle or supplied selector assumption remains. Dynamic guard generation and final selector tautology reproduce the literal encoder exactly.
- FamilyFold2461, FamilyCap2461: actual reverse recursion over arbitrary finite formula list from formed lookup, exact historical right-associated Selector.family, polynomial cap using original family_resource and actual physical frame length. Stage bound includes every possible prefix.
- ResidualTerm2461: exact marked numeric residual on any legal raw list, including exact singleton passthrough and empty contradiction.
- TermWord2461, ActualResidual2461: the genuine historical native WRep, obtained through archived proven formed→native compiler and D2458's independently verified packed list lookup and count. Main theorem residual_native_legal proves one actual fixed native WRep gives the exact BatchModel.residual on any ConePack-encoded all-legal list.

The validity checker must reject malformed raw rows before checking the residual receipt. This is already a required condition of the actual checkPack, so the legal-list restriction is the correct physical interface; it is not a solver existence or model assumption. A total native program is produced even on malformed input, but its exact normalized residual is not asserted there.

All ten modules replayed, no sorryAx or new axioms, Lean 4.26.0. No push. Remaining global I3/U2 assembly involves actual fixed checker and dynamic/scalar controller construction, not residual rendering.
