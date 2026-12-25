import PaperIIPCMVerifyBoundedCNF
import PaperIIPCMVerifyPreparedReduction
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMVerifyPreparedFit
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATTape PaperI.NativeSATClauseRun
open PaperI.OrdinaryRawSemantic (formula_width_le formula_width_attained)
open PCMKernelClosure PCMClocked
open PCMVerifyLoadCode (wire wire_len)
open PCMVerifyLoadFinish (H)
open PCMVerifyClauses (flag hasWidth)
open PCMVerifyMonitor (markerTape)
open PCMVerifyTokens (M run)
open PCMClockSplice (zeroTape)
open PCMCutoff (iter)

theorem flag_width (a : Bits) (f : CNF) (ha:0<a.length) (hf:namesFit a f) :
    flag a 0 f.flatten=1 ↔ formulaWidth f=a.length := by
  have hle:formulaWidth f≤a.length:=(formula_width_le f _).mpr (fun c hc l hl=>by have:=hf c hc l hl;omega)
  have hflag:flag a 0 f.flatten=1↔hasWidth a f.flatten=true:=by
    unfold flag
    by_cases h:hasWidth a f.flatten=true <;> simp [h]
  rw [hflag]
  constructor
  · intro hw
    obtain ⟨l,hl,he⟩:=List.any_eq_true.mp hw
    obtain ⟨c,hc,hl'⟩:=List.mem_flatten.mp hl
    have hw':l.zeroBasedName+1=a.length:=beq_iff_eq.mp he
    have hh:=Selector.literal_lt_width hc hl'
    omega
  · intro he
    obtain ⟨c,hc,l,hl,hv⟩:=formula_width_attained f (by omega)
    exact List.any_eq_true.mpr ⟨l,List.mem_flatten.mpr ⟨c,hc,hl⟩,beq_iff_eq.mpr (hv.trans he)⟩

theorem verdict_eq (a : Bits) (f : CNF) (ha:0<a.length) (hf:namesFit a f) :
    (decide (assignmentTrue a f=true ∧ flag a 0 f.flatten=1))=semanticVerify f a := by
  have hw:=flag_width a f ha hf
  have hA:assignmentTrue a f=f.all (fun c=>c.any (litTrue a)):=rfl
  rw [hA]
  unfold semanticVerify
  by_cases he:formulaWidth f=a.length
  · by_cases hb:f.all (fun c=>c.any (litTrue a))=true <;> simp [he,hb,hw]
  · by_cases hb:f.all (fun c=>c.any (litTrue a))=true <;> simp [he,Ne.symm he,hb,hw]

def routine : PCMEnum.Routine := PCMDecisionTwin.routine PCMVerifyLink.spec 1

/-- Genuine same native prepared verifier, not a semantic implementation,
correct for every actual encoded CNF with a fitting nonempty assignment.
Too-long fitting assignments are rejected by the actual width marker.
The exact ordinary degree is two, including complete loader and scan. -/
theorem prepared_fitted (a : Bits) (f : CNF) (ha:0<a.length) (hf:namesFit a f) :
    decisionRaw routine (wire a (formulaBits f))=RawParser.verify (encodeCNF f) (mark a) := by
  let F:=formulaBits f
  let Y:=wire a F
  let T:=(Y.length+2)^2
  let pre:=List.replicate a.length true++[false]++a
  have hY:Y=pre++F:=rfl
  have hpre:pre.length+1=H a:=by simp [pre,H,Nat.two_mul,Nat.add_assoc]
  have hbase:3≤Y.length+2:=by dsimp [Y];rw [wire_len];omega
  have hTb:3*(Y.length+2)≤T:=by
    unfold T
    rw [pow_two,Nat.mul_comm 3]
    exact Nat.mul_le_mul_left _ hbase
  have haT:a.length<T:=by have hy:=wire_len a F;change Y.length=2*a.length+1+F.length at hy;omega
  obtain ⟨n,h,k,hn,hr⟩:=PCMVerifyBoundedCNF.fittedCNF pre T 0 0 a f (by decide) (by decide) ha (by omega) hf
  change run (pre++F) _ n=_ at hr
  rw [←hY,hpre] at hr
  simp only [Nat.add_zero] at hr
  let b:=semanticVerify f a
  have hV:decide (assignmentTrue a f=true∧flag a 0 f.flatten=1)=b:=verdict_eq a f ha hf
  have hr':run Y (PCMDecisionTwin.cfg T (2*base 0) (H a) 0 0 (tapeWord T a) (markerTape T a.length)) n=
      PCMDecisionTwin.cfg T (if b then M.q else M.q+1) h k k (tapeWord T a) (markerTape T a.length):=by
    rw [hr]
    by_cases hv:assignmentTrue a f=true∧flag a 0 f.flatten=1
    · have hb:b=true:=by simpa [hv] using hV.symm
      simp [hv,hb]
    · have hb:b=false:=by simpa [hv] using hV.symm
      simp [hv,hb]
  have ht:M.q≤(run Y (PCMDecisionTwin.cfg T (2*base 0) (H a) 0 0 (tapeWord T a) (markerTape T a.length)) n).state:=by
    rw [hr'];change M.q≤(if b then M.q else M.q+1);split <;> omega
  obtain ⟨t,ht',hfull⟩:=PCMVerifyLink.linked_run a F T n haT ht
  rw [hr',PCMReuseTwin.lift_cfg] at hfull
  have hrun:iter (step .decision (some (PCMDecisionTwin.code PCMVerifyLink.spec)) Y)
      (PCMDecisionTwin.cfg T 0 0 0 0 (zeroTape T) (zeroTape T)) t=
        PCMDecisionTwin.cfg T (if b then PCMVerifyLink.spec.q else PCMVerifyLink.spec.q+1) h k k
          (tapeWord T a) (markerTape T a.length):=by
    rw [PCMDecisionTwin.initial_cfg] at hfull
    have he:PCMVerifyLink.offset+(if b then M.q else M.q+1)=(if b then PCMVerifyLink.spec.q else PCMVerifyLink.spec.q+1):=by
      by_cases hb:b=true <;> simp [hb,PCMVerifyLink.spec,PCMVerifyLink.q,Nat.add_assoc]
    change iter (step .decision (some (PCMDecisionTwin.code PCMVerifyLink.spec)) Y)
      (PCMDecisionTwin.cfg T 0 0 0 0 (zeroTape T) (zeroTape T)) t=
        PCMDecisionTwin.cfg T (PCMVerifyLink.offset+(if b then M.q else M.q+1)) h k k
          (tapeWord T a) (markerTape T a.length) at hfull
    rw [he] at hfull
    exact hfull
  have htT:t≤T:=by
    have hy:=wire_len a F
    change Y.length=2*a.length+1+F.length at hy
    change n≤2*F.length+1 at hn
    omega
  have hv:=PCMDecisionTwin.routine_correct PCMVerifyLink.spec 1 Y t h k k (tapeWord T a) (markerTape T a.length) b htT hrun
  change decisionRaw routine Y=RawParser.verify (encodeCNF f) (mark a)
  rw [decisionRaw,routine,hv]
  rw [RawParser.verify,RawParser.parse_complete,show RawParser.stripMarker (mark a)=some a from (RawParser.stripMarker_iff _ _).mpr rfl]

#print axioms flag_width
#print axioms verdict_eq
#print axioms prepared_fitted
end ATG.PaperII.PCMVerifyPreparedFit
