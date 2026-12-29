import PaperIIExactNegative2442
import PaperIIOrdinaryOldTotal1070
import PaperIISourceOrdinaryTerminal1070
import PaperIIPCMIOUSActual1068

/-! Direct native PCM assembly of U1 and I2. The standard-negative
direction uses only actual native→ordinary completeness. The positive
model is the actual historical PCM source quotient; no externally
assumed proof-model existence is used. -/
namespace ATG.PaperII.ExactPCM2442
open ATG.BinaryPVFOL ATG.PaperII.ExactSourceTransfer2434
open ATG.PaperII.ExactNegative2442
open ATG.PaperII.SourceModel ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII.ActualPCMModel1070 ATG.PaperII.OrdinaryOldTotal1070
open ATG.PaperII.SourceOrdinaryTerminal1070 ATG.PaperII.SourceV0Comprehension1070
open ATG.PaperII.SourceOldBinding1069 ATG.PaperII.SourceMarkerClosure
open ATG.PaperII.PCMClosure ATG.PaperII.PCMFinite ATG.PaperII.PCMFiniteModel
open ATG.PaperII.PCMClockedChecker PNP.Complexity
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem actual_terminal_transfer (U : Large PaperI.Native.Bits) (g : Nat→Routine)
    (cl : CNClosed U g) (hg : Covers g) : TerminalTransfer U g cl := by
  intro E F d t Z W v hd hv
  exact (old_terminal_coord U g cl hg (old_satisfies_V0 U g cl) E F d hd v).mpr ⟨t,Z,W,hv⟩

/-- U1, the exact conventional binary sentence in the true-universal-open
extension of the actual intrinsic formed calculus with sharp induction. -/
theorem U1_pcm (pcm : PCM V FP PS H PC) :
    ¬ TrueSharpProvable (.not BinaryTDec) := by
  obtain ⟨P,cl,hg,ht,_hV0⟩:=actual_pcm_model pcm
  apply exact_source_nonproof_neg P.U P.g cl
  intro n s
  exact typed_to_literal P.U P.g cl hg (actual_terminal_transfer P.U P.g cl hg) ht n s

theorem U1_ious (io : IOUS V FP H) :
    ¬ TrueSharpProvable (.not BinaryTDec) :=
  U1_pcm (PCMIOUSActual1068.actual_ious_implies_pcm io)

/-- I2, the same conventional D_bin and the same exact proof calculus. -/
theorem I2_pcm (pcm : PCM V FP PS H PC) (hne : PneqNP) :
    ¬ TrueSharpProvable BinaryTDec ∧ ¬ TrueSharpProvable (.not BinaryTDec) :=
  ⟨standard_Dbin_nonproof hne,U1_pcm pcm⟩

theorem I2_ious (io : IOUS V FP H) (hne : PneqNP) :
    ¬ TrueSharpProvable BinaryTDec ∧ ¬ TrueSharpProvable (.not BinaryTDec) :=
  ⟨standard_Dbin_nonproof hne,U1_ious io⟩

#print axioms actual_terminal_transfer
#print axioms U1_pcm
#print axioms U1_ious
#print axioms I2_pcm
#print axioms I2_ious
end
end ATG.PaperII.ExactPCM2442
