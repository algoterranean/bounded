import PaperIConventionalNativeComposition
import PaperIIPCMTotalSerial
import PaperIConventionalSourceBad
import PaperIStandardNativeReduction

namespace PaperI.ConventionalDecode
open PNP.Strings PNP.Problems PNP.Complexity PNP.Intuitionistic.SATArithmetic
open ATG.PaperII PaperI.Native PaperI.RawSearchDecisionCompiler
open PCMKernelClosure PCMNormalizeSearch PCMSearchTwin
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0 ATG.CanonicalStrings
open PaperI.HardNative PaperI.AdviceTheory PaperI.OrdinaryVerifier ATG.GuardedSubpowerDiagonal
open PaperI.OrdinaryInterpreterTransfer PaperI.StandardClocked

def markerSpec : Spec where
  q:=1
  action:=fun _ _ w v=>⟨1,1,w,1,v,1,2⟩
  pos:=by decide
  legal:=by intro s a w v hs ha hw hv;simp [hw,hv]

theorem marker_total : TotalRaw (fun _=>[true]) := by
  refine ⟨markerSpec,1,by decide,?_⟩
  intro F T hT
  refine ⟨1,by simp,?_⟩
  rw [PCMTotalSerial.base_eq,FairProducer.iterate, FairProducer.iterate,initial_cfg]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide)
    (by simp [List.getD_eq_getElem?_getD]) (by simp [List.getD_eq_getElem?_getD])]
  simp [markerSpec,PCMSearchTwin.cfg,appendAction]

theorem raw_total_to_marked_WRep (g:Word→Word) (hg:TotalRaw g) : WRep g := by
  apply PCMTotalSerial.to_WRep
  exact PCMTotalSerial.append g (fun _=>[true]) hg marker_total

theorem native_stream_separation (g:Word→Word) (hg:TotalRaw g)
    (hgood:∀ w f,Decoded 0 [] [] w f→g w=orderedCore f)
    (hbad:∀ w,decode w=none→(g w).length%3=1)
    (hcomplete:NPcomplete MachineComplexity.language) (hne:PneqNP) : ¬NativePolySAT := by
  intro h
  exact hne (npc_in_p_implies_p_eq_np ⟨_,hcomplete,
    native_stream_source_inP h g (raw_total_to_marked_WRep g hg) hgood hbad⟩)

theorem native_stream_original_lower (g:Word→Word) (hg:TotalRaw g)
    (hgood:∀ w f,Decoded 0 [] [] w f→g w=orderedCore f)
    (hbad:∀ w,decode w=none→(g w).length%3=1)
    (hcomplete:NPcomplete MachineComplexity.language) (hne:PneqNP)
    (d:Nat) (hd:2≤d) (n:NEnv stdCanonical) (s:SEnv stdCanonical) :
    ¬Provable (theory 1 subpowerGuards) (OriginalLower d) ∧
    ¬Provable (theory 1 subpowerGuards) (.not (OriginalLower d)) := by
  apply original_lower_independent_if_no_native_polySAT d hd n s
  intro h
  exact native_stream_separation g hg hgood hbad hcomplete hne (native_polySAT_equiv_clockSAT.mpr h)

#print axioms marker_total
#print axioms raw_total_to_marked_WRep
#print axioms native_stream_separation
#print axioms native_stream_original_lower
end PaperI.ConventionalDecode
