import PaperIIPCMVerifyOverflowCNF
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMVerifyEncodedComplete
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATTape PaperI.NativeSATClauseRun
open PCMKernelClosure PCMClocked
open PCMVerifyLoadCode (wire wire_len)
open PCMVerifyLoadFinish (H)
open PCMVerifyMonitor (markerTape)
open PCMVerifyTokens (M run)
open PCMClockSplice (zeroTape)
open PCMCutoff (iter)

theorem reject_of_scan (a F : Bits)
    (hscan:∀ T,a.length<T→∃ n h k,n≤2*F.length+1 ∧
      run (wire a F) (PCMDecisionTwin.cfg T (2*PaperI.NativeSATCode.base 0) (H a) 0 0 (tapeWord T a) (markerTape T a.length)) n=
        PCMDecisionTwin.cfg T (M.q+1) h k k (tapeWord T a) (markerTape T a.length)) :
    decisionRaw PCMVerifyPreparedFit.routine (wire a F)=false := by
  let Y:=wire a F
  let T:=(Y.length+2)^2
  have hbase:3≤Y.length+2:=by dsimp [Y];rw [wire_len];omega
  have hTb:3*(Y.length+2)≤T:=by unfold T;rw [pow_two,Nat.mul_comm 3];exact Nat.mul_le_mul_left _ hbase
  have haT:a.length<T:=by have hy:=wire_len a F;change Y.length=2*a.length+1+F.length at hy;omega
  obtain ⟨n,h,k,hn,hr⟩:=hscan T haT
  have ht:M.q≤(run Y (PCMDecisionTwin.cfg T (2*PaperI.NativeSATCode.base 0) (H a) 0 0 (tapeWord T a) (markerTape T a.length)) n).state:=by
    change M.q≤(run (wire a F) _ n).state
    rw [hr];change M.q≤M.q+1;omega
  obtain ⟨t,ht',hfull⟩:=PCMVerifyLink.linked_run a F T n haT ht
  rw [hr,PCMReuseTwin.lift_cfg,PCMDecisionTwin.initial_cfg] at hfull
  have hRun:iter (step .decision (some (PCMDecisionTwin.code PCMVerifyLink.spec)) Y)
      (PCMDecisionTwin.cfg T 0 0 0 0 (zeroTape T) (zeroTape T)) t=
        PCMDecisionTwin.cfg T (PCMVerifyLink.spec.q+1) h k k (tapeWord T a) (markerTape T a.length):=by
    simpa [PCMReuseTwin.cfg2,PCMVerifyLink.spec,PCMVerifyLink.q,Nat.add_assoc] using hfull
  have htT:t≤T:=by
    have hy:=wire_len a F
    change Y.length=2*a.length+1+F.length at hy
    change n≤2*F.length+1 at hn
    omega
  exact PCMDecisionTwin.routine_correct PCMVerifyLink.spec 1 Y t h k k (tapeWord T a) (markerTape T a.length) false htT hRun

theorem prepared_overflow (a : Bits) (f : CNF) (ha:0<a.length)
    (hf:∃ c∈f,∃ l∈c,a.length≤l.zeroBasedName) :
    decisionRaw PCMVerifyPreparedFit.routine (wire a (formulaBits f))=false := by
  apply reject_of_scan
  intro T hT
  let pre:=List.replicate a.length true++[false]++a
  have hpre:pre.length+1=H a:=by simp [pre,H,Nat.two_mul,Nat.add_assoc]
  obtain ⟨n,h,k,hn,hr⟩:=PCMVerifyOverflowCNF.cnfOverflow pre T 0 0 a f (by decide) (by decide) ha (by omega) hf
  refine ⟨n,h,k,by omega,?_⟩
  change run (pre++formulaBits f) _ n=_ at hr
  rw [hpre] at hr
  exact hr

theorem prepared_empty_invalid (f : CNF) (hf:f≠[]) :
    decisionRaw PCMVerifyPreparedFit.routine (wire [] (formulaBits f))=false := by
  apply reject_of_scan
  intro T hT
  obtain ⟨n,h,k,hn,hr⟩:=PCMVerifyOverflowCNF.emptyAssignmentReject [false] T 0 0 f (by decide) (by decide) hf
  exact ⟨n,h,k,by omega,hr⟩

/-- The actual fixed degree-two prepared verifier is now exact on
ALL physically encoded valid CNFs and ALL assignment words, including
too short, too long, missing and unsatisfying assignments. -/
theorem prepared_encoded (a : Bits) (f : CNF) :
    decisionRaw PCMVerifyPreparedFit.routine (wire a (formulaBits f))=
      RawParser.verify (encodeCNF f) (mark a) := by
  have hneg:(decisionRaw PCMVerifyPreparedFit.routine (wire a (formulaBits f))=false)→
      RawParser.verify (encodeCNF f) (mark a)=false:=by
    intro h
    apply Bool.eq_false_of_not_eq_true
    intro hv
    have he:mark (formulaBits f)=encodeCNF f:=rfl
    rw [←he] at hv
    have hh:=PCMVerifyPreparedPositive.prepared_positive a (formulaBits f) hv
    rw [h] at hh
    exact Bool.false_ne_true hh
  by_cases ha:a=[]
  · subst a
    by_cases he:f=[]
    · subst f
      change decisionRaw PCMVerifyPreparedFit.routine (wire [] [])=true
      exact PCMVerifyPreparedPositive.empty_accept
    · have h:=prepared_empty_invalid f he
      exact h.trans (hneg h).symm
  · have ha':0<a.length:=List.length_pos_iff.mpr ha
    by_cases hf:namesFit a f
    · exact PCMVerifyPreparedFit.prepared_fitted a f ha' hf
    · have hb:∃ c∈f,∃ l∈c,a.length≤l.zeroBasedName:=by
        by_contra! h
        exact hf (fun c hc l hl=>by have :=h c hc l hl;omega)
      have h:=prepared_overflow a f ha' hb
      exact h.trans (hneg h).symm

#print axioms reject_of_scan
#print axioms prepared_overflow
#print axioms prepared_encoded
end ATG.PaperII.PCMVerifyEncodedComplete
