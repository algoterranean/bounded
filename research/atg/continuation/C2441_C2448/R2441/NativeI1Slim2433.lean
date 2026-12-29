import ArchivedWeakFamily2441
import PaperIIOrdinaryOldTotal1070
import PaperIISourceOrdinaryTerminal1070
import PaperIIPCMIOUSActual1068

/-! I1 exact actual native positive source and checked negative family.
Avoids all separate ordinary UDec-standard, Henkin completeness,
strictness and hard-characteristic wrappers. Only the genuine PCM
controller and actual terminal source transfer remain archive imports. -/
namespace PaperI.Seven.NativeI1Slim2433
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SourceMarkerClosure
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.SourceOldBinding1069
open ATG.PaperII.SourceV0Comprehension1070 ATG.PaperII.ActualPCMModel1070
open ATG.PaperII.OrdinaryOldTotal1070 ATG.PaperII.SourceOrdinaryTerminal1070
open ATG.GrammarVPVSorted
open PCMClosure PCMFinite PCMFiniteModel PCMClockedChecker
open PaperI.OrdinaryVerifier
open PaperI.Seven.NativeBUnion2433 PaperI.Seven.NativeWeakStages2433
noncomputable section
set_option maxHeartbeats 1500000

theorem actual_terminal_transfer (U : Large PaperI.Native.Bits)
    (g : Nat → Routine) (cl : CNClosed U g) (hg : Covers g) :
    TerminalTransfer U g cl := by
  intro E F d t Z W v hd hv
  exact (old_terminal_coord U g cl hg (old_satisfies_V0 U g cl) E F d hd v).mpr ⟨t,Z,W,hv⟩

/-- Positive actual source model per characteristic, no premise on
standard P vs NP. Every covered smaller stage is then handled by
the checked NativeWeakStages2433 semantic transfer. -/
theorem pcm_anchored_B_positive (p : Nat) (hp : 0<p)
    (pcm : PCM V FP PS H PC) :
    ∃ M : Model.{0,0}, Satisfies M (AnchoredBUnion p) ∧
      ∃ n : NEnv M, ∃ s : SEnv M,Holds M n s OrdinaryTDecFormula := by
  obtain ⟨P, cl, hg, ht, _⟩ := actual_pcm_model pcm
  let M := oldModel P.U P.g cl
  let n : NEnv M := fun _ => M.zero
  let s : SEnv M := fun _ => defaultCar P.U P.g cl .str
  exact ⟨M,old_source_B_union P.U P.g cl p hp,n,s,
    typed_to_literal P.U P.g cl hg (actual_terminal_transfer P.U P.g cl hg) ht n s⟩

theorem all_covered_positive (p : Nat) (hp : 0<p)
    (pcm : PCM V FP PS H PC) :
    AllCoveredNonproof p (.not OrdinaryTDecFormula) := by
  obtain ⟨M,hM,n,s,hD⟩ := pcm_anchored_B_positive p hp pcm
  exact covered_nonproof_model p _ M hM n s (fun h=>h hD)

/-- Exact I1: every stated weak stage has both nonproof polarities.
No external choice-of-second-prime or additional PneqNP hypothesis. -/
theorem I1_all (premise : PCM V FP PS H PC ∨ IOUS V FP H) (p : Nat) [Fact p.Prime] :
    AllCoveredNonproof p OrdinaryTDecFormula ∧
    AllCoveredNonproof p (.not OrdinaryTDecFormula) := by
  have pcm : PCM V FP PS H PC := premise.elim id PCMIOUSActual1068.actual_ious_implies_pcm
  refine ⟨?_,all_covered_positive p (Fact.out : p.Prime).pos pcm⟩
  by_cases h:p=2
  · letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact all_covered_negative p 3 (by omega)
  · letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact all_covered_negative p 2 h

/-- Same result with the frozen archived names, not merely the local
predicate spellings; their equality is kernel-checked by rfl. -/
theorem I1_all_archived (premise : PCM V FP PS H PC ∨ IOUS V FP H)
    (p : Nat) [Fact p.Prime] :
    PaperI.Seven.ArchivedWeakFamily2441.ArchivedAllNonproof p OrdinaryTDecFormula ∧
    PaperI.Seven.ArchivedWeakFamily2441.ArchivedAllNonproof p (.not OrdinaryTDecFormula) := by
  obtain ⟨h1,h2⟩ := I1_all premise p
  exact ⟨(PaperI.Seven.ArchivedWeakFamily2441.archived_family_exact p _).mp h1,
    (PaperI.Seven.ArchivedWeakFamily2441.archived_family_exact p _).mp h2⟩

#print axioms I1_all_archived
#print axioms actual_terminal_transfer
#print axioms pcm_anchored_B_positive
#print axioms all_covered_positive
#print axioms I1_all
end
end PaperI.Seven.NativeI1Slim2433
