import NativeTypedAssembly2441
import PaperIIActualPCMModel1070
import PaperIISourceOrdinaryValid1070
import PaperIIPCMIOUSActual1068

/-! Final exact I1 assembly. The only remaining archived dependencies
are actual PCM source realization, actual represented code/rank-name
generation, and IO-US-to-PCM. The literal model/terminal transfer and
archival weak-family equivalences are already verified locally. -/
namespace PaperI.Seven.NativeI1Final2441
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SourceMarkerClosure
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.ActualPCMModel1070
open ATG.PaperII.SourceOrdinaryValid1070
open PCMClosure PCMFinite PCMFiniteModel PCMClockedChecker
open PaperI.OrdinaryVerifier
open PaperI.Seven.NativeTypedAssembly2441 PaperI.Seven.ArchivedWeakFamily2441
noncomputable section
set_option maxHeartbeats 1500000

/-- The exact rank-name interface is discharged by the actual old native
code/rank producer, with explicit represented q and width and rank fields. -/
theorem actual_rank_names (U : Large PaperI.Native.Bits) (g : Nat → Routine)
    (hg : Covers g) : RankNames U g := by
  intro E
  exact ⟨qRep U g hg E,bRep U g hg E,RRep U g hg E,represented_rank_exact U g hg E⟩

/-- No standard P≠NP premise. PCM alone yields precise literal
independence simultaneously throughout every covered archived stage. -/
theorem I1_pcm (pcm : PCM V FP PS H PC) (p : Nat) [Fact p.Prime] :
    ArchivedAllNonproof p OrdinaryTDecFormula ∧
    ArchivedAllNonproof p (.not OrdinaryTDecFormula) := by
  obtain ⟨P,cl,hg,ht,_⟩:=actual_pcm_model pcm
  exact covered_independence_from_typed p P.U P.g cl hg (actual_rank_names P.U P.g hg) ht

theorem I1_ious (io : IOUS V FP H) (p : Nat) [Fact p.Prime] :
    ArchivedAllNonproof p OrdinaryTDecFormula ∧
    ArchivedAllNonproof p (.not OrdinaryTDecFormula) :=
  I1_pcm (PCMIOUSActual1068.actual_ious_implies_pcm io) p

theorem I1_all_archived (premise : PCM V FP PS H PC ∨ IOUS V FP H)
    (p : Nat) [Fact p.Prime] :
    ArchivedAllNonproof p OrdinaryTDecFormula ∧
    ArchivedAllNonproof p (.not OrdinaryTDecFormula) :=
  premise.elim (fun h=>I1_pcm h p) (fun h=>I1_ious h p)

#print axioms actual_rank_names
#print axioms I1_pcm
#print axioms I1_ious
#print axioms I1_all_archived
end
end PaperI.Seven.NativeI1Final2441
