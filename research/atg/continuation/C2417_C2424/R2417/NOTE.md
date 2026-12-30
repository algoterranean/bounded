# I1: native weak-hierarchy independence (DRAFT pending full replay)

## Exact native integration

`NativeWeakIndependence.lean` is the I1 integration source. It refers to the actual literal old-language formula `PaperI.OrdinaryVerifier.OrdinaryTDecFormula`, actual literal `Provable`, and archived concrete `PCM` and `IOUS` hypotheses with their actual native representations. No fresh axioms or `sorry` declarations are introduced. No claim that PCM or IOUS itself follows from standard P ≠ NP is made.

The intended statement `I1_all` proves both nonprovability directions in the following covered systems, given PCM or IO-US alone (not requiring P ≠ NP):
- V0 and its old true-bounded augmentation;
- all rational proper bare interpreter stages and the whole proper bare union;
- the proper anchored union, anchored base, upper and lower stages in any fixed prime characteristic, including the true old bounded augmentation;
- lower stages with all separately fixed prime-power grants.

The old truth extension is exactly the archival anchored-base class: universally interpreted old **bounded-number** matrices true in the standard historical list model. It is not the entire full true theory and does not contain arbitrary existential-string sentences. The source provides explicit inclusions for nonaugmented versions. No claim for full TV0 or the full-scale endpoint is implied by I1. No claim for all theories under TV0 is made.

Negative model: archived `ordinary_TDec_anchored_union_nonproof`, using two distinct primes. The choice of a complementary prime requires no extra conjectural premise. Positive model: archived `actual_pcm_model`, `old_satisfies_TV0`, `typed_to_literal`, and `actual_terminal_transfer`. The new bounded truth preservation follows by exact coordinate transfer `all_old_bounded_env` and `PaperI.PrefixStandard.std_evalI` from the canonical standard-string interpretation to the historical list interpretation. The whole anchored proper union's proof inclusion into TV0 plus true old bounded matrices follows from `TV0_satisfies_nativeOnly`, `TV0_BGrant` and literal Henkin completeness `proofIncl_iff_models`. This upgrades the previous C2391 bare source-integration candidate to explicit augmented and characteristic-indexed families, without changing the old formula.

## Kernel status

- **Checked now**: `LiteralTransfer.lean` was compiled against independently rebuilt actual archived `TwoSortedSemantics`, `TwoSortedProof`, and `PaperIIIDeductiveLattice`. Six theorem declarations pass and the exact axiom output is recorded in `transfer-lean.log`; one theorem has no axioms, and the five others only have standard Lean axioms. No sorryAx. These are genuine literal-calculus transfer lemmas, **not** an end-to-end verification of I1.
- **Awaiting dependency replay**: the full native integration `NativeWeakIndependence.lean` has been source-inspected but is not kernel verified. Its dependencies are included in the central shared 1774-module replay. The last observed build was still processing early prerequisites, before the needed native modules. Elaboration adjustments may be needed; do not report I1 as Lean-verified until the full file succeeds and its axiom audit is inspected.
- No archival module modified; no commit/push.

Replay of the native file when dependencies are available: use Lean v4.26.0, the shared replay's olean search path and Mathlib paths, and run `lean research/atg/continuation/C2417_C2424/R2417/NativeWeakIndependence.lean`. Record exact stdout/stderr and exit status; confirm that all printed axioms contain no sorryAx.

### Reduced dependency route

The native file no longer imports `PaperIIOrdinaryTV0Independence1070`, whose conventional standard PneqNP branch is unnecessary for I1. It uses `PaperIIOrdinaryOldTotal1070`, `PaperIISourceMCVP1070`, `PaperIISourceOrdinaryTerminal1070`, and `PaperIIPCMIOUSActual1068` instead, reproducing the short exact `actual_terminal_transfer` derivation from archived source. The frozen manifest inventory's closure calculator gives 1705 distinct dependencies (formerly 1718), omitting 13 standard-equivalence modules. The still-large actual PCM/ordinary-model path is inherently required. `PaperIHardProperUnion` is retained because it defines the literal archived bare proper union (and adds only seven modules over the former terminal positive-model dependency). No archive source changed.
