import ResidualTerm2461
import PaperIIForwardActual2442
import PaperIIPCMRecordCompose
namespace ATG.PaperII.RawGuard2461
open ATG.PaperII ATG.PaperII.PCMKernelClosure ATG.PaperII.PCMRecordCompose
open ATG.PaperII.ForwardStages2442 ATG.PaperII.ForwardActual2442
open ATG.C2438 ATG.BinaryPVFormation ATG.BinaryPVCut
noncomputable section

theorem actual_formed_unary_WRep (t:Term 1):
 ∃ f:Word→Word,WRep f ∧ ∀ w,f w=(evalTerm t (fun _=>markNum w)).bits := by
 obtain ⟨g,hg,he⟩:=nativeCodeRealizer_actual (.compose t)
 let f:=fun w=>g (packFields [PaperI.Native.mark] w)
 have hp:WRep (packFields [PaperI.Native.mark]):=packFields_rep _ (by
   intro h hh; simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
   subst h;exact PCMMarker.marker_rep)
 refine ⟨f,PCMWordCompFull.wordComp _ _ hg hp,fun w=>?_⟩
 change g (packFields [PaperI.Native.mark] w)=_
 have hc:packFields [PaperI.Native.mark] w=inputCode (fun _ :Fin 1=>markNum w):=by
   simp [packFields,inputCode,List.ofFn_succ,marked_bits,PaperI.Native.mark]
 rw [hc,he]
 rfl
#print axioms actual_formed_unary_WRep
end
end ATG.PaperII.RawGuard2461
