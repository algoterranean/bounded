import PaperIIOrdinaryOldTotal1070
import PaperIIOrdinaryTV0Standard1070
import PaperIISourceMCVP1070
import PaperIISourceOrdinaryTerminal1070
import PaperIIPCMIOUSActual1068
/-! Main old-language conditional independence theorem, with no
uneliminated formed checker symbols. Both proof directions refer to
the literal old-language Cook--Nguyen V0+MCVP axiom set and the
actual old-language OrdinaryTDecFormula (genuine SAT decision with
both clocked terminal polarities). The ordinary PNP.PneqNP hypothesis
makes the standard sentence false; the actual PCM hull gives a
genuine TV0 model where the same sentence is true. Mathematical PCM
or IO-US remains an additional external hypothesis. -/
set_option maxHeartbeats 1200000
namespace ATG.PaperII.OrdinaryTV0Independence1070
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0 ATG.MonotoneTV0
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.TypedNativeTotal
open ATG.PaperII.SourceOldBinding1069 ATG.PaperII.SourceV0Comprehension1070
open ATG.PaperII.SourceOrdinaryTerminal1070 ATG.PaperII.SourceMarkerClosure
open ATG.PaperII.SourceMCVP1070 ATG.PaperII.OrdinaryOldTotal1070
open ATG.PaperII.ActualPCMModel1070 ATG.PaperII.OrdinaryTV0Standard1070
open PCMClosure PCMFinite PCMFiniteModel PCMClockedChecker
open PaperI.OrdinaryVerifier
open PNP.Complexity
open ATG.GrammarVPVSorted
noncomputable section
abbrev Bits:=PaperI.Native.Bits

theorem actual_terminal_transfer (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(hg:Covers g):
    TerminalTransfer U g cl:=by
  intro E F d t Z W v hd hv
  exact (old_terminal_coord U g cl hg (old_satisfies_V0 U g cl) E F d hd v).mpr ⟨t,Z,W,hv⟩

theorem actual_pcm_tv0_model (pcm:PCM V FP PS H PC):
    ∃ (M:Model.{0,0}),Satisfies M TV0Axiom ∧ ∃ (n:NEnv M)(s:SEnv M),Holds M n s OrdinaryTDecFormula:=by
  obtain ⟨P,cl,hg,ht,hV0⟩:=actual_pcm_model pcm
  let M:=oldModel P.U P.g cl
  let n:NEnv M:=fun _=>M.zero
  let s:SEnv M:=fun _=>defaultCar P.U P.g cl .str
  exact ⟨M,old_satisfies_TV0 P.U P.g cl,n,s,
    typed_to_literal P.U P.g cl hg (actual_terminal_transfer P.U P.g cl hg) ht n s⟩

theorem old_tv0_nonproof_neg_from_PCM (pcm:PCM V FP PS H PC):
    ¬Provable TV0Axiom (.not OrdinaryTDecFormula):=by
  obtain ⟨M,hM,n,s,h⟩:=actual_pcm_tv0_model pcm
  exact countermodel_nonproof M hM n s (fun hn=>hn h)

theorem ordinary_tv0_independent_from_PneqNP_PCM (pcm:PCM V FP PS H PC)(hne:PneqNP):
    ¬Provable TV0Axiom OrdinaryTDecFormula ∧ ¬Provable TV0Axiom (.not OrdinaryTDecFormula):=
  ⟨old_tv0_nonproof_if_conventional_PneqNP hne,old_tv0_nonproof_neg_from_PCM pcm⟩

theorem ordinary_tv0_independent_from_PneqNP_IOUS (io:IOUS V FP H)(hne:PneqNP):
    ¬Provable TV0Axiom OrdinaryTDecFormula ∧ ¬Provable TV0Axiom (.not OrdinaryTDecFormula):=
  ordinary_tv0_independent_from_PneqNP_PCM (PCMIOUSActual1068.actual_ious_implies_pcm io) hne

#print axioms actual_terminal_transfer
#print axioms actual_pcm_tv0_model
#print axioms old_tv0_nonproof_neg_from_PCM
#print axioms ordinary_tv0_independent_from_PneqNP_PCM
#print axioms ordinary_tv0_independent_from_PneqNP_IOUS
end
end ATG.PaperII.OrdinaryTV0Independence1070
