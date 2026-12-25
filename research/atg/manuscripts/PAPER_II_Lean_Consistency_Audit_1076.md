# Paper II — manuscript-to-Lean consistency audit (Cycle 1076)

**Source manuscript:** `PAPER_II_Conditional_SAT_Independence_Rev941.tex` and its 19-page PDF.  
**Revised manuscript:** `PAPER_II_Conditional_SAT_Independence_Rev1076.tex` / PDF.  
**Evidence:** archived `formalization/FIFTYFIRST_PASS_AUDIT.txt`, `REVIEW_FIFTYFIRST.md`, crosswalks 1057, 1070, 1072, 1073, exact source modules below. The final frozen audit records 1,826 modules and 13,979 named theorem declarations across the project, not 13,979 Paper II headline theorems. All cited Lean sources occur in its complete inventory with exact SHA-256. This audit compares statement and hypothesis content against the independently replayed source and audit, rather than rerunning all 1,826 modules. It is not a new external novelty/peer review.

## Executive conclusion

**The conditional endpoint theorem is materially stronger as a verification result than the Rev941 text indicated.** Both nonproofs for the identical actual conventional terminal SAT decision formula are kernel-checked *without additional native-implementation hypotheses*, assuming conventional `PNP.Complexity.PneqNP` and the external mathematical PCM or IO-US premise in the explicitly enumerated native routine families. The ordinary standard equivalence in both directions with conventional `PeqNP` is also checked. The actual old-language `TV0Axiom`, formed `LiteralVPV`, binary `SharpProvable` and the normalized Jeřábek source `PrintedProvable` calculi have separate appropriate theorem interfaces. The last source inclusion is syntactic, not merely a change of standard interpretation.

The old raw-word hard anchor is also checked directly from conventional P≠NP, with finite portfolios and finite hardwiring compiled, but this does **not** supply a SAT terminal-totality model. The protected-family and packed-cone results are checked with explicit compositional and specialization interfaces; the old-family compression and strict common descent are not self-cofinality for newly generated raw terms.

**No P≠NP-only independence result for general PV₁/TV⁰, arbitrary theory presentation, or arbitrary standard-equivalent P=NP formula is established.** The recursive relative oracle construction is still a paper proof, not a kernel-verified oracle model. The manuscript's generic arbitrary finite-parameter LCC criterion and raw-anchor no-totality inference are not all closed in Lean: the independently completed PCM implementation does not close every alternate LCC route.

## Numbered statements in Rev941

| Rev941 result | Exact coverage | Checked key sources / declarations and boundary |
|---|---|---|
| **4.2** LCC iff canonical finite-parameter hull satisfies conventional terminal totality | **Partial for the exact general theorem; actual construction and both logical directions at explicit interfaces** | `PaperIISourceLCC.actual_source_lcc` produces actual first-terminal trace and capped clock under full LCC, fair list, checker/readiness/runtime and coverage hypotheses; `PaperIISourceNecessity.hull_necessity` extracts actual NO certificates conditional on represented mutual generator/certificate coverage and packing closure. `PaperIILiteralNativeSentence.literal_native_nonproof` names the actual literal VPV formula. In the concrete PCM unary route all native compiler and closure conditions subsequently discharge (see 5.2); the exact arbitrary raw-word hull LCC→totality interface remains separate. |
| **4.3** LCC suffices for nonproof; standard P≠NP supplies other polarity | **Fully checked for PCM/IO-US in exact endpoint calculi; arbitrary LCC version conditional on source/model interface** | `PaperIIConventionalFullEquivalence1069.conventional_PeqNP_iff_native`, `conventional_PeqNP_iff_literal`; `PaperIIOrdinaryTV0Standard1070.standard_old_ordinary_iff`; `PaperIIBinarySharpSAT1071.binary_standard_iff`. `PaperIIOrdinaryTV0Independence1070.ordinary_tv0_independent_from_PneqNP_PCM`, `_IOUS`; `PaperIIBinarySATFinal1071.binary_independent_from_PneqNP_PCM`, `_IOUS`; `PaperIIBinaryPrintedFinal1072.printed_sat_independent_from_PneqNP_PCM`, `_IOUS`; `PaperIIPCMOnlyMathematical1068.literal_from_conventional_PneqNP_PCM`; `PaperIIPCMIOUSIndependence1068.literal_from_conventional_PneqNP_IOUS`. No unqualified PV₁ nomenclature across every presentation. |
| **5.2** PCM suffices, IO-US suffices | **Closed actual native mathematical implication and endpoint nonproofs** | `PCMClosure.FP, PS, PC` use actual unary clocked word routines and numeric native partial outputs, `PCMClockedChecker.H` is the actual enumeration, `PCM` bounds distinct conflict lengths. `PaperIIPCMIOUSActual1068.actual_ious_implies_pcm` constructs genuine masking, tail deletion and constant-zero native program. `PaperIIPCMOnlyMathematical1068.actual_preSpec` compiles native timed/source/two-clock/search wrappers; `PaperIIActualPCMModel1070.actual_pcm_model` produces actual typed totality plus V⁰ model; `PaperIIOrdinaryTV0Independence1070.actual_pcm_tv0_model` establishes exact old TV⁰. This uses verified fair *numeric-round* certificate enumeration, not an assertion that each literal prefix byte-equals the paper's elementary-step dovetail. |
| **6.1** recursive oracle with no partial local conflict modulus, tally biimmunity | **Paper-only** | No independently checked Paper II oracle construction, oracle circuit evaluator or priority-stage proof is identified. Paper III's oracle degree results are unrelated. Maintain as an external mathematical argument requiring its own formalization and mathematical review, including finite-injury restraint and query model. No ordinary nonrelativized separation follows. |
| **7.1** hard-anchor cofinality suffices for totality | **Actual cofinality→LCC checker verified under explicit NativeClosure; totality of arbitrary raw hull remains a separate interface** | `PaperIIAnchorBadTrace1073.badCheck_sound/complete, flag_valid_never, flag_invalid_eventual` prove actual counterexample learner; `PaperIIAnchorNegativeTrace1073.R_sound, makeNeg_correct` verify actual Q history, first r+1 failed witnesses and fixed certificate; `PaperIIAnchorNativeInterfaces1073.concrete_anchor_lcc`, `PaperIIAnchorCofinalLCC1073.cofinal_lcc` preserve exact guard/key semantics. Residual `NativeClosure.guard, transform, comp, produce`, variable-index uniform native polynomial checker compilation and arbitrary raw-hull LCC-to-terminal-totality transfer. Cofinality not from P≠NP alone. |
| **7.2** one-witness extension iff no reduction | **Exact ultrafilter/finite-consistency proof with explicit routine closure and P-type scope** | `PaperIIExtension.native_extension_iff_no_reduction` uses unit/intersection guards and finite portfolio closure. `PaperIIMultiAnchorPType1072.protected_extension_exact_PType` includes exact projected Boolean guard type and retained unbounded old length; its singleton family covers this obstruction. It does not assert full old ambient ultrafilter projection or arbitrary new term closure. |
| **7.3** common region of infinitely descending negative degrees from P≠NP plus no total hull | **Actual hard anchor and common descent verified; model-to-noLCC bridge not fully closed** | `PaperIIHardConventional1073.conventional_no_uniform_raw_search`, `PaperIIHardPortfolioNative1073.hard_portfolio_conventional, actual_conventional_hard_anchor` use ordinaryFP and actual native portfolio/hardwire, conventional P≠NP only. `PaperIIRegionReduction1072.actual_region_refinement`, `PaperIICommonDescent1073.actual_common_descent`, `PaperIIHardCommonDescent1073.hard_common_descent` produce a common nonempty live filter and fixed strict descending sequence by native disjunction, under the no-least and explicit closure interfaces. `PaperIIAnchorDescentFinal1073.hard_common_descent_native` discharges no-least from absence of LCC for the encoded checker plus NativeClosure; the implication from absence of any raw terminal-totality hull to this no-LCC hypothesis is not independently closed. Ambient positive and internally negative are distinct. |
| **7.4** full-projection, degree-preserving cone compression | **Actual packed ultrafilter structural theorem verified under explicit FP closure/specialization** | `PaperIIConePackedFilter.full_cone_compression`: full old projection, packed valid nonempty list, each fixed slot, genuine Dword negative, old positives/negatives, order reflection, selected ambient positives. Assumes `Specializes` (fixed finite packing specialization of FP/guards/transformers), guard/transformer/term lifts, slot and embed closure. No effective family or uniform exponent required; not a machine-proof of all possible FP closure instantiations. Countable-limit iterated-packing commentary is not independently closed by the single-extension theorem. |
| **7.5** strict common bound below the complete old negative order | **Structural statement verified with no-least and explicit closure/enumeration** | `PaperIIStrictCone1072.strict_common_negative` requires old negative family covers every relevant old negative, `noLeast`, specialization/lifts and reduction composition; `strict_below_chain` requires old strict adjacent nonreductions. A no-total hull hypothesis must still yield no-least via the separate general LCC argument; P≠NP alone does not imply no-least. |
| **7.6** simultaneous protected negatives iff no reduction to a finite disjunction | **Exact family theorem verified with explicit finite-transformer and guard closure** | `PaperIIMultiAnchorObstruction1072.protected_family_extension_iff` for any nonempty family and actual finite Dword; `PaperIIMultiAnchorPType1072.protected_extension_exact_PType` checks exact old P-guard type and unboundedness; `PaperIIProtectedCone1072.protected_old_cofinal` proves actual old-family cofinality under old finite-obstruction premise, with full cone projection and stated closure. Does not settle new-formula self-cofinality. |

## Major C1076-verified developments added to Rev1076 text

1. The exact conditional endpoint theorem, including separate actual formed/old/binary and normalized-source calculi, and exact standard conventional equivalence. No residual implementation premises for this specific PCM/IO-US route.
2. Direct proof inclusion from the normalized Jeřábek Defs. 2.1–2.2 source `PrintedProvable` to `SharpProvable` (base sharply bounded induction, formed functions, guarded notation, open PIND, actual first-order rules). The separately indexed grammar has a forward interpretation but no claimed inverse source adapter for an arbitrary target sentence. The manuscript cites Jeřábek's published paper and author PDF as already verified in `PAPER_II_CYCLE1072_PV1_SOURCE_COMPARISON.md`.
3. The actual P≠NP-only hard anchor is now stated explicitly as a kernel-checked theorem (nonprincipal/unbounded U, internal negative identity, ambient positive; no extra native closure). This is not an independence theorem.
4. Explicit checked native no-LCC → no-least → common descent, exact finite protected-family P-type criterion, cofinality over all **old** negatives under the protected-family obstruction, and remaining new-term self-cofinality.
5. Internal formulation transfer (both directions of actual provable equivalence within the checked old-language calculus) via `PaperIIOrdinaryFormulationTransfer1070.ordinary_tv0_equivalent_independent`; no claim of transfer by standard equivalence alone.

## Boundaries and revisions

- General LCC proof remains in the mathematical body with an explicit warning that arbitrary-finite-parameter mechanization is incomplete; do not conflate the concrete unary PCM route, fully implemented, with generic raw-word anchor route.
- The older prose called a generic true-universal FP expansion the PV₁ presentation. Revision states canonical formed/binary presentations explicitly and treats true-universal agreement as a separate model fact; the exact verified binary theory is numerical formed PV + sharply bounded ordinary induction / normalized source inclusion, not arbitrary true universal expansions or all formal systems called PV₁.
- Statement of PCM's mathematical premise gives partial numerical count bounds only on nonempty rows; no implication from P≠NP, no last-index bound and no runtime convergence assumption.
- Recursive relative oracle theorem is prominently labeled paper-only.
- Common-region proof and strict cone remain exactly conditional on no-total/its verified no-LCC/no-least interface. The finite-projection compression, simultaneous protected negatives and old cofinality have real checked structural scope, but no claim of all native closure instantiations or self-cofinality.
- Independent review is necessary before public submission. No new ATG results retrofitted, no unrelated geometric variants added, no prior citations or figures removed.

## Evidence manifest

The following SHA-256 values are verified directly from the restored sources against the final inventory.

| Source | Exact SHA-256 |
|---|---|
| `PaperIISourceLCC.lean` | `e6add99132c9f9592faa8eff578f410e4408ace0ade42d0c88302791ecda0de4` |
| `PaperIISourceNecessity.lean` | `539af69417172ec986adede8c11a91689cb02b0c5d1aa31c96ac93b9551113ad` |
| `PaperIILiteralNativeSentence.lean` | `1b6a70dd7cbce42fe0d6bad61a7421a03682a932e56947610889d06455c8f0c6` |
| `PaperIIConventionalFullEquivalence1069.lean` | `4387a665a0cd1d8eeb6d3855fe87084226014363e47d8a104a9a8e72c00cd10e` |
| `PaperIIOrdinaryTV0Standard1070.lean` | `9d77c957a6c6483714be436558ab70c5917d0ac60c3559307cf242f64f5120c6` |
| `PaperIIBinarySharpSAT1071.lean` | `d7f16f1202b67cc739a106f5e2e88f915726cb07c496d9664a707899de517534` |
| `PaperIIOrdinaryTV0Independence1070.lean` | `63b7cbf8df322cec3a88f422f9112b13e778301a36ccde1264c0e4ff8ff58db1` |
| `PaperIIBinarySATFinal1071.lean` | `619e4a5f8bef68f71455666dc62b89d8ad4ef4b8953ea9c19a133f79e4ec55a9` |
| `PaperIIBinaryPrintedFinal1072.lean` | `b802606f0f0cf01d1fae64a4494dfdf6d196aae27d290532470b766be041520d` |
| `PaperIIPCMOnlyMathematical1068.lean` | `11617b8e7d3a2d43e551e99f1f6dd6c72bdc9924420ca2e325204d29e0e3be75` |
| `PaperIIPCMIOUSIndependence1068.lean` | `3c3c716d12ddb2522f08132dfb5f31599dfb6e9794891a43cb744fa9ccb76b95` |
| `PaperIIPCMClosure.lean` | `c3f56ea722d0450ffdd8d9a0f764498463ec88b54ab81b40a90f8a75ed51521b` |
| `PaperIIPCMClockedChecker.lean` | `7ffca16bdcf33496550b645ce0cdad5b4d1f433fa409ad4acdf49fc6e4453955` |
| `PaperIIPCMIOUSActual1068.lean` | `7c449898c8ac34e805aa1be3a555e5f20b4d2f4978e9cb39dfc1cede698ab19a` |
| `PaperIIActualPCMModel1070.lean` | `8218a82182cfd5d0c51fe1642cc52cfb2affef60bffdb6892cb0e082905d947c` |
| `PaperIIAnchorBadTrace1073.lean` | `0ca357027fcc9353ed81ec2779443f7868f1a4364cb6082ac2bb1e76621d1fd6` |
| `PaperIIAnchorNegativeTrace1073.lean` | `19a6b4d32faf0a980b2c1f0407dbb0d5b70f91b8bdd23612997c19ab49856181` |
| `PaperIIAnchorNativeInterfaces1073.lean` | `079b056fd0cdeb3d5ad547af07bc17784835477eaa069d7947463332994d16e6` |
| `PaperIIAnchorCofinalLCC1073.lean` | `06bdcae4f7515f246a72a19fa6baa8284e5fb1d27a29fafd56d62b3608f284b6` |
| `PaperIIExtension.lean` | `7b1ee92fffa90fe13a476f9887a3af274851c8b9436d1aee64f29ab9db3cfe12` |
| `PaperIIMultiAnchorPType1072.lean` | `0c4ca0abeab2aef2960284070f6306cf41bf0d7a7b391863a0b3055533407a43` |
| `PaperIIHardConventional1073.lean` | `9be08f66d7ec66f419b894ae6b03296da42579bfefdda620589cbbc16d2d70d9` |
| `PaperIIHardPortfolioNative1073.lean` | `68ed2c384494a1cbe9873714b7e2195e32783489a4e9a2a5637814a52a0da7ac` |
| `PaperIIRegionReduction1072.lean` | `05b797f2075ee9c8b285bb4e9b28d6e7aa425f7e002af0e53026a36ef8024aad` |
| `PaperIICommonDescent1073.lean` | `34d1a897a6eb1821b5fc64c2a14171a804c5c3754ba7b742918d272ea5d7a1d0` |
| `PaperIIHardCommonDescent1073.lean` | `4e74de73c3e7b7322dc5d6afa223b5a3e0f337e3f1cc48f9000204c071b1c7db` |
| `PaperIIAnchorDescentFinal1073.lean` | `831f3a9faaa8547c07a80aa8b09d0c5d978c7ab65db0af83d229bbafdb11f8cc` |
| `PaperIIConePackedFilter.lean` | `dbac23c8ab05ea27bcd898db5ec5dd57244cea10cff4df10d12b302a66c43664` |
| `PaperIIStrictCone1072.lean` | `4c25c0192454802fb63012d6f721ba5881a15dca21f986f1788102f1293aa3ef` |
| `PaperIIMultiAnchorObstruction1072.lean` | `f2e1b1fcdc21f60d2f16985bebcc134439a719f61d4441956b1b2d5f2bc14f76` |
| `PaperIIProtectedCone1072.lean` | `cd6e000bac617e373ea111b14dde41f82c45c39c1b9bf6535bea4a774185b05e` |
| `PaperIIOrdinaryFormulationTransfer1070.lean` | `3648632808e58b25981b96655b89f01f64e01823cb8b091fbe99518bc01136db` |
| `PaperIIBinaryPrintedAxioms1072.lean` | `1be47af9878c951bfad5e84d1f38666d247c9d677926ed1a3c4ca9fd7b3f85a5` |
| `PaperIIBinaryPrintedOrder1072.lean` | `687002b871045d6d2a704104b20c3cc5438826d413e08b759c413cefeed20bcc` |
| `PaperIIBinaryPrintedLanguage1072.lean` | `c881b1c0e9110c3de63abd83f1c6b39e5d4df40418f244ce69bed4b7c332f10b` |
