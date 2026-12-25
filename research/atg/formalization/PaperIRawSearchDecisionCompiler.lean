import PaperIRawSearchVerify
import PaperIRawDecisionStop
namespace PaperI.RawSearchDecisionCompiler
open ATG.PaperII PaperI.Native
open PCMKernelClosure PCMClocked PCMEnum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000
/-- Actual standard native fixed-degree SAT decision, in genuine first
terminal rows and the ordinary raw verifier. -/
def NativePolySAT : Prop :=
  ∃ E : Bits,∃ C : Code,∃ d : Nat,0<d ∧ parseMarked .decision E=some C ∧
    ∀ F : Bits,∃ (t : Nat) (cs : List Config) (v : Bool),t≤(F.length+2)^d ∧ firstTerminalRows .decision C F t cs ∧
      (cs.getD t (initial .decision (some C) t)).state=(if v then C.q else C.q+1) ∧
      (v=true↔∃ w : Bits,RawParser.verify (mark F) (mark w)=true)

theorem native_search_to_poly_decision (r : Routine)
    (hs:∀ F : Word,(∃ a : Word,RawParser.verify (mark F) (mark a)=true)→checkSearch r F=true) :
    NativePolySAT := by
  obtain ⟨R,hR⟩:=checkSearch_rep r
  obtain ⟨E,C,d,hd,hp,hT⟩:=total_decision_of_routine R
  refine ⟨E,C,d,hd,hp,?_⟩
  intro F
  obtain ⟨t,cs,ht,hfirst,hfinal⟩:=hT F
  refine ⟨t,cs,checkSearch r F,ht,hfirst,?_,checkSearch_decides r hs F⟩
  rwa [hR F] at hfinal

#print axioms native_search_to_poly_decision
end
end PaperI.RawSearchDecisionCompiler
