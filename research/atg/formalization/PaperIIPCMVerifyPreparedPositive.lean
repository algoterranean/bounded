import PaperIIPCMVerifyPreparedFit
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMVerifyPreparedPositive
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATTape PaperI.NativeSATClauseRun
open PCMKernelClosure
open PCMVerifyLoadCode (wire)
open PCMVerifyLoadFinish (H)
open PCMVerifyMonitor (markerTape marker_read marker_good gain)
open PCMVerifyTokens (M run)
open PCMClockSplice (read_good zeroTape)
open PCMCutoff (iter)

theorem empty_accept :
    decisionRaw PCMVerifyPreparedFit.routine (wire [] [])=true := by
  let Y:=wire [] []
  let T:=9
  have hr:run Y (PCMDecisionTwin.cfg T (2*base 0) (H []) 0 0 (tapeWord T []) (markerTape T 0)) 1=
      PCMDecisionTwin.cfg T M.q (H []) 0 0 (tapeWord T []) (markerTape T 0):=by
    have he:=PCMVerifyTokens.rawStep Y T (base 0) (H []) 0 0 (tapeWord T []) (markerTape T 0)
      (by decide) (by decide) (by decide) (tape_good _ _ _) (read_good _ _ (marker_good _ _))
    have hi:inputSymbol Y (H [])=3:=by decide
    have hv:(markerTape T 0).getD 0 0=1:=by rw [marker_read _ _ _ (by omega)];rfl
    rw [hi,hv] at he
    simpa [run,iter,base,actionRaw,Q,yes,hold,moveInput,moveHead,tape_origin,tapeWord,
      PCMVerifyTokens.md,PCMVerifyMonitor.dest,M,PCMVerifyTokens.M,PCMVerifyMonitor.spec,PCMVerifyTokens.P,PaperI.NativeSATCode.spec,
      gain,H,Y,wire] using he
  have ht:M.q≤(run Y (PCMDecisionTwin.cfg T (2*base 0) (H []) 0 0 (tapeWord T []) (markerTape T 0)) 1).state:=by
    rw [hr];rfl
  obtain ⟨t,htB,hfull⟩:=PCMVerifyLink.linked_run [] [] T 1 (by decide) ht
  simp only [List.length_nil] at hfull
  rw [show wire [] []=Y from rfl] at hfull
  rw [hr,PCMReuseTwin.lift_cfg,PCMDecisionTwin.initial_cfg] at hfull
  have hRun:iter (step .decision (some (PCMDecisionTwin.code PCMVerifyLink.spec)) Y)
      (PCMDecisionTwin.cfg T 0 0 0 0 (zeroTape T) (zeroTape T)) t=
      PCMDecisionTwin.cfg T PCMVerifyLink.spec.q (H []) 0 0 (tapeWord T []) (markerTape T 0):=hfull
  have hbound:t≤(Y.length+2)^(1+1):=by change t≤9;change t≤8 at htB;omega
  exact PCMDecisionTwin.routine_correct PCMVerifyLink.spec 1 Y t (H []) 0 0 (tapeWord T []) (markerTape T 0) true hbound hRun

/-- Every true ordinary raw formula/certificate pair is accepted by
the actual fixed degree-two prepared decision routine. This is
completeness only; soundness on malformed and too-short cases is still
a distinct obligation. -/
theorem prepared_positive (a F : Bits) (hv:RawParser.verify (mark F) (mark a)=true) :
    decisionRaw PCMVerifyPreparedFit.routine (wire a F)=true := by
  obtain ⟨b,hb,f,hf,hsem⟩:=(RawParser.verify_iff _ _).mp hv
  have hb':b=a:=List.append_cancel_right hb
  subst b
  have hF:formulaBits f=F:=List.append_cancel_right hf
  subst F
  have hw:a.length=formulaWidth f:=by
    have hs:=hsem
    unfold semanticVerify at hs
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hs).1
  by_cases he:a=[]
  · subst a
    have hw0:formulaWidth f=0:=by simpa using hw.symm
    cases f with
    | nil=>exact empty_accept
    | cons c cs=>
      have hbody:c.any (litTrue [])=true:=by
        unfold semanticVerify at hsem
        have hh:=(Bool.and_eq_true_iff.mp hsem).2
        simp only [List.all_cons,Bool.and_eq_true] at hh
        exact hh.1
      obtain ⟨l,hl,ht⟩:=List.any_eq_true.mp hbody
      have hx:=Selector.literal_lt_width (by simp : c∈c::cs) hl
      omega
  · have ha:0<a.length:=List.length_pos_iff.mpr he
    have hfit:namesFit a f:=fun c hc l hl=>by
      have hh:=Selector.literal_lt_width hc hl
      omega
    rw [PCMVerifyPreparedFit.prepared_fitted a f ha hfit]
    exact hv

#print axioms empty_accept
#print axioms prepared_positive
end ATG.PaperII.PCMVerifyPreparedPositive
