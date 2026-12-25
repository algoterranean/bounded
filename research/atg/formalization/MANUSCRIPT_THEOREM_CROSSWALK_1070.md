# Rev941 manuscript-to-kernel crosswalk update — Cycle 1070

This is a delta against the detailed theorem-by-theorem crosswalk `MANUSCRIPT_THEOREM_CROSSWALK_1057.md`, not a declaration of completed manuscripts. All new graph files below independently owner-checked with the pinned Lean 4.26.0 and Mathlib; separate audit requested.

## Paper I
- The main parity/bridge/clock-free theorem map in 1057 is unchanged. Its ordinary SAT clock lower-bound scope remains exactly as stated there; P≠NP alone is not proven independent of TV0/PV1.
- Theorem 9.1 `thm:mfv`: now has actual old-language MFV terminal sentence, designated unlike-prime countermodel both directions from modular prefix, actual standard native evaluator terminal time a²+8a+2 and fixed ordinary-degree clock, full two-sided independence in covered prime subpower families/stages. See `PAPER_I_MFV_STATUS_1065.md` if present and the independently checked modules PaperIMFVNativeFinish, PaperIMFVInterpreterTransfer, PaperIMFVFixedClock, PaperIMFVFixedHierarchy. General separate bare-V0 derivability of the reduction not inferred.
- Theorem 13.1 `thm:revdfa`: literal NFin↔PHP and WFin/WL/WL2m↔RUN↔onehot/published Nguyen SinglePATH in actual bounded theory, custom proof calculus transfer, standard truth and the exact six independently verified supplied-run sentences. VTC0 proves NUMONES→PHP→NFin via actual published definition. Ajtai original V0 PHP nonproof and inclusion VTC0⊆VNC1 are cited prior results, not re-proven. See `PAPER_I_DFA_STATUS_1069.md`.
- The exact old-language POW2 TV0 variants and relational grammar cut were checked earlier. Latest separate source-agent binary named-code work (see BINARY_PV_NAMED_STATUS_1069.md and successors) substantially improves the bridge but does not itself establish the final intrinsic named actual binary N_term claim. Do not conflate existing relational translation with intrinsic named code.
- Theorem 10.1 sparse actual native separation, 11.2 internal full/once pumping↔EXP, and 12.1 general arithmetic-initial horizon equivalence retain explicit open interfaces from 1057; existing ordinary finite combinatorics and concrete POW2 model do not alone discharge them.

## Paper II
The 1057 LCC/PCM/anchor/extension/cone/finite descent scope remains the reference for the model-theoretic hypotheses. Native finite simulation/certificates and actual source closure progressed greatly in later cycles; consult the independent current owner reports and the exact audit. In particular actual conventional stack controllers, produced raw terminal rows and source simulators are not by themselves actual all-newly-generated-code cofinality or PCM from P≠NP. No bare-premise independence of general P≠NP implied. See PAPER_II_CYCLE1069_STATUS.md and the separate Cycle1070 owner reports, which supersede old native-kernel gaps at precisely the proved interfaces.

## Paper III
- All structural theorem maps in 1057 (CRT, strict dense rational chains, cross, two-coordinate order, antichain, joint sign realization, finite pattern, mixed primes, profile closure, finite/compact lattices and selected effectivity) remain unchanged, no extrapolation to all intermediate theories.
- Theorem 13.1 `thm:dfa-rev` is now exact as explained for Paper I above.
- **Newly closed: `prop:graphind`, clause (1), directed and undirected path-versus-closed-cut certificates**. There is one actual selected p-modular subpower hull for each distinct prime pair p,q simultaneously refuting both literal statements. Both are standard true. This supplies genuine independent sentences in every fixed prime whole subpower theory, all corresponding proper rational anchored stages and union, bare proper rational stages and V0. No combined modular or arbitrary intermediate theory claim.
  1. PaperIIIGraphCertificateSyntax (7): actual old-language GraphValid/simple path/distinct row/edge and closed cut matrix; literal full sentence equivalence in arbitrary two-sorted models.
  2. PaperIIIGraphResidue (13): actual polynomial representation of layered modular graph, source/target, unique forward successor and predecessor, genuine symmetric variant from bounded comprehension.
  3. PaperIIIGraphPathExtraction (6): in any V0 model no represented closed cut; actual injective path cannot move backwards, extends by bounded induction, must outlast n.
  4. PaperIIIGraphModWitness (4): bounded actual path projection into residue prefix array and exact ModSem; `path_or_cut_implies_mod` in every V0 model, both graph classes, each fixed positive q.
  5. PaperIIIGraphStandard (6): true standard canonical path/cut via explicit repeated-vertex splice, minimum walk length, finite injectivity, actual packed onehot path or trimmed reachable-set word.
  6. PaperIIIGraphPathCutIndependence (9): `actual_graph_pathcut_joint_countermodel`, `actual_graph_every_prime_independent`, literal proof transfers to actual anchored/bare stages and bare V0. Uses genuine square seed lower bound, cap adequacy and true standard countermodel to negation.
  Remaining clauses (2)–(4): supplied Hall/matching, König and integral flow/mincut/augmentation, not implied automatically by graph path-or-cut. Their exact old-language certificate/reduction proofs remain a useful next target. No claim of full joint graph proposition yet; no new geometric variant was introduced.

## New exact source manifest & axiom audit
8357f5198d4e16e74fbf6c5bc95bad23eccd4b22a71e16356df7c0849d108ca3  research/atg/formalization/PaperIIIGraphCertificateSyntax.lean
94a3c34c1a52c2166ec37abe42d3668657af1a61031b8940b203876685da0b71  research/atg/formalization/PaperIIIGraphResidue.lean
f738007fd83f3307611e3c20c173ada5873b4ec5002972d9a4410f02346c91ca  research/atg/formalization/PaperIIIGraphPathExtraction.lean
0272cb868493cf75485c7ab2841ab664624d85ee026cdcb6c5240f17f499740e  research/atg/formalization/PaperIIIGraphModWitness.lean
2b1628cd40b597389dbee9b32725d00b05c22e83d3a347b19b0ea2b31597cbc8  research/atg/formalization/PaperIIIGraphStandard.lean
7f07e6512259a84cc27987bea2c81439b0a33089cf8f28568ee258bb411b9856  research/atg/formalization/PaperIIIGraphPathCutIndependence.lean
45 printed theorems; no sorryAx or added axiom in any successful source. See PAPER_III_GRAPHCERT_AXIOMS_1070.txt.
