import PaperIRawSearchVerify
import PaperIHardStandardTruth

namespace PaperI.HardNative
open ATG.PaperII PaperI.Native PCMKernelClosure PCMClocked PCMEnum
open PaperI.RawSearchDecisionCompiler
noncomputable section
set_option maxHeartbeats 1500000

theorem fixed_solver_implies_search_check (d : Nat) (hd:0<d) (h : NativeFixedSolver d) :
    ∃ r : Routine,∀ F : Bits,(∃ w : Bits,RawParser.verify (mark F) (mark w)=true)→checkSearch r F=true := by
  obtain ⟨E,C,hE,hS⟩:=h
  let r : Routine:=⟨E,List.replicate (d-1) false⟩
  have hd' : r.degree=d:=by unfold r Routine.degree;simp;omega
  refine ⟨r,?_⟩
  intro F hf
  obtain ⟨w,hw⟩:=hf
  let T:=(F.length+2)^d
  let cs:=makeChain (step .search (some C) F) (initial .search (some C) T) T
  have hc:checkRows .search (some C) F T cs=true:=
    (checkRows_exact _ _ _ _ _).mpr ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
  obtain ⟨hstate,hout⟩:=hS F w cs hw hc
  let z:=cs.getD T (initial .search (some C) T)
  change z.state=C.q at hstate
  change RawParser.verify (mark F) (mark z.output)=true at hout
  have hlast:actualLast .search r.code (mark F) r.degree=some (C,z):=by
    unfold actualLast
    rw [hd',show r.code=E from rfl,hE,unmark_mark]
    rfl
  unfold checkSearch searchRaw searchValue
  rw [hlast]
  change RawParser.verify (mark F) (mark (if z.state == C.q then z.output else []))=true
  rw [hstate]
  simpa using hout

#print axioms fixed_solver_implies_search_check
end
end PaperI.HardNative
