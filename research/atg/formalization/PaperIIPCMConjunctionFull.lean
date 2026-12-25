import PaperIIPCMQuadConjunction

/-! The unrestricted BRep conjunction kernel. Each arbitrary source
descriptor is decoded or mapped to genuine immediate rejection.
Each source runs its own physical unary timer and packed simulation,
not the serial wrapper's larger clock. Separate work pairs and actual
input rewind yield conjunction for all native routines. -/
namespace ATG.PaperII.PCMConjunctionFull
open PaperI.Native PCMDecisionFull PCMClocked PCMKernelClosure
open PCMClockSplice (zeroTape)
open PCMQuadConjunction (drun crun)
open PCMCutoff (iter iter_add iter_chain)
abbrev Source:=PCMDecisionFull.Spec

theorem source_choice (r : PCMEnum.Routine) :
    ∃ (P : Source) (e : Nat),∀ F,decisionValue (PCMFullClockWrapper.routine P e) (mark F)=decisionValue r (mark F) := by
  cases he:parseMarked .decision r.code with
  | none =>
    refine ⟨PCMFullDecode.noSpec,0,?_⟩
    intro F
    rw [PCMFullDecode.no_value]
    simp [decisionValue,actualLast,he]
  | some C =>
    exact ⟨PCMFullDecode.decode C (PCMFullDecode.parsed_legal he),r.degreeWord.length,PCMFullDecode.decode_value he⟩

theorem source_value (P : Source) (e : Nat) (F : Word) :
    let L:=(F.length+2)^(e+1)
    decisionValue (PCMFullClockWrapper.routine P e) (mark F)=
      ((PCMSimulatedPrefix.srcRun P F L L).state==P.q) := by
  intro L
  have hp:=ATG.PaperII.Loader.serialize_exact .decision (code P) (code_legal P)
  have hsource : actualLast .decision (PCMFullClockWrapper.routine P e).code (mark F) (PCMFullClockWrapper.routine P e).degree=
      some (code P,PCMSimulatedPrefix.srcRun P F L L) := by
    simp only [PCMFullClockWrapper.routine,PCMEnum.Routine.degree,List.length_replicate,actualLast,hp,unmark_mark,Bind.bind,Option.bind]
    unfold PCMSimulatedPrefix.srcRun
    rw [iter_chain]
  rw [decisionValue,hsource]
  rfl

def degree (e f : Nat) : Nat := max (2*(e+1)+13) (2*(f+1)+13)+2

theorem target_bound (b d e : Nat) (hb:2≤b) :
    let L:=b^d
    let M:=b^e
    let _T0:=b^(max (2*d+13) (2*e+13))
    let T:=b^(max (2*d+13) (2*e+13)+2)
    PCMFiveSector.offset 0 L 5≤T ∧ PCMFiveSector.offset 0 M 5≤T ∧
      PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1+
      (PCMPolynomialClock.elapsed b e+(15*M+31)+(10*M+31)+M*(40*M+152)+1)+b≤T := by
  intro L M T0 T
  obtain ⟨hcap,hbound⟩:=PCMFullClockWrapper.wrapper_bound b d hb
  obtain ⟨hcap',hbound'⟩:=PCMFullClockWrapper.wrapper_bound b e hb
  have h0:b^(2*d+13)≤T0:=Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have h1:b^(2*e+13)≤T0:=Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  have hb0:b≤T0:=by
    have h:=Nat.pow_le_pow_right (show 0<b by omega) (show 1≤max (2*d+13) (2*e+13) by omega)
    rw [Nat.pow_one] at h
    exact h
  have hT:4*T0≤T:=by
    have hmul:4≤b^2:=by have h:=Nat.pow_le_pow_left hb 2;exact h
    dsimp [T,T0]
    rw [Nat.pow_add,Nat.mul_comm 4]
    exact Nat.mul_le_mul_left _ hmul
  change PCMFiveSector.offset 0 L 5≤b^(2*d+13) at hcap
  change PCMFiveSector.offset 0 M 5≤b^(2*e+13) at hcap'
  change PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1≤b^(2*d+13) at hbound
  change PCMPolynomialClock.elapsed b e+(15*M+31)+(10*M+31)+M*(40*M+152)+1≤b^(2*e+13) at hbound'
  exact ⟨by omega,by omega,by omega⟩

def routine (P Q : Source) (e f : Nat) : PCMEnum.Routine :=
  PCMFullClockWrapper.routine (PCMQuadConjunction.spec (PCMTwoClockWrapper.spec P (e+1)) (PCMTwoClockWrapper.spec Q (f+1)))
    (degree e f-1)

theorem actualLast_routine (R : Source) (a : Nat) (F : Word) :
    let T:=(F.length+2)^(a+1)
    actualLast .decision (PCMFullClockWrapper.routine R a).code (mark F) (PCMFullClockWrapper.routine R a).degree=
      some (code R,iter (step .decision (some (code R)) F) (initial .decision (some (code R)) T) T) := by
  intro T
  have hp:=ATG.PaperII.Loader.serialize_exact .decision (code R) (code_legal R)
  simp only [PCMFullClockWrapper.routine,PCMEnum.Routine.degree,List.length_replicate,actualLast,hp,unmark_mark,Bind.bind,Option.bind]
  rw [iter_chain]

set_option maxHeartbeats 1000000 in
theorem source_conjunction (P Q : Source) (e f : Nat) (F : Word) :
    decisionValue (routine P Q e f) (mark F)=
      (decisionValue (PCMFullClockWrapper.routine P e) (mark F) &&
        decisionValue (PCMFullClockWrapper.routine Q f) (mark F)) := by
  let d:=e+1
  let g:=f+1
  let b:=F.length+2
  let L:=b^d
  let M:=b^g
  let T:=b^(degree e f)
  let P' := PCMTwoClockWrapper.spec P d
  let Q' := PCMTwoClockWrapper.spec Q g
  let R:=PCMQuadConjunction.spec P' Q'
  have hb:2≤b:=by dsimp [b];omega
  obtain ⟨hcap,hcap',hbound⟩:=target_bound b d g hb
  change PCMFiveSector.offset 0 L 5≤T at hcap
  change PCMFiveSector.offset 0 M 5≤T at hcap'
  change PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1+
      (PCMPolynomialClock.elapsed b g+(15*M+31)+(10*M+31)+M*(40*M+152)+1)+b≤T at hbound
  obtain ⟨t,c,ht,hr,hv⟩:=PCMTwoClockWrapper.full_run P d F T hcap
  obtain ⟨u,z,hu,hs,hw⟩:=PCMTwoClockWrapper.full_run Q g F T hcap'
  change t≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1 at ht
  change u≤PCMPolynomialClock.elapsed b g+(15*M+31)+(10*M+31)+M*(40*M+152)+1 at hu
  have hP:drun P' F T t=c:=by rw [PCMDecisionTwin.initial_cfg] at hr;exact hr
  have hQ:drun Q' F T u=z:=by rw [PCMDecisionTwin.initial_cfg] at hs;exact hs
  let v:Bool:=(PCMSimulatedPrefix.srcRun P F L L).state==P.q
  let w:Bool:=(PCMSimulatedPrefix.srcRun Q F M M).state==Q.q
  have hv':c.state=if v then P'.q else P'.q+1:=hv
  have hw':z.state=if w then Q'.q else Q'.q+1:=hw
  have htP:P'.q≤(drun P' F T t).state:=by rw [hP,hv'];split <;> omega
  have htQ:Q'.q≤(drun Q' F T u).state:=by rw [hQ,hw'];split <;> omega
  obtain ⟨n,y,hn,hy,hy'⟩:=PCMQuadConjunction.combinedRun P' Q' F T t u htP htQ
  have hnT:n≤T:=by change n≤t+u+b at hn;omega
  have hbool:∀ (k : Nat) (a : Bool), ((if a then k else k+1)==k)=a:=by
    intro k a
    cases a
    · change (k+1==k)=false
      exact beq_eq_false_iff_ne.mpr (by omega)
    · simp
  rw [hP,hQ,hv',hw',hbool,hbool] at hy'
  change y.state=if v&&w then R.q else R.q+1 at hy'
  have hterminal:(code R).q≤y.state:=by change R.q≤y.state;rw [hy'];split <;> omega
  let stepR:=step .decision (some (code R)) F
  let y0:=initial .decision (some (code R)) T
  have hrun:iter stepR y0 n=y:=by
    unfold y0
    rw [initial_cfg]
    exact hy
  have hfreeze:∀ k,iter stepR y k=y:=by
    intro k;induction k with
    | zero=>rfl
    | succ k ih=>rw [iter,ih];exact terminal_frozen hterminal
  have hfull:iter stepR y0 T=y:=by
    conv_lhs => arg 3;rw [show T=n+(T-n) by omega]
    rw [iter_add,hrun,hfreeze]
  have hd:degree e f-1+1=degree e f:=by unfold degree;omega
  have hroutine:routine P Q e f=PCMFullClockWrapper.routine R (degree e f-1):=rfl
  have ha:actualLast .decision (routine P Q e f).code (mark F) (routine P Q e f).degree=some (code R,y):=by
    rw [hroutine,actualLast_routine,hd]
    change some (code R,iter stepR y0 T)=some (code R,y)
    rw [hfull]
  rw [decisionValue,ha,source_value,source_value]
  change (y.state==R.q)=(v&&w)
  rw [hy',hbool]

theorem arbitrary_routines (r s : PCMEnum.Routine) :
    BRep (fun F=>decisionRaw r F && decisionRaw s F) := by
  obtain ⟨P,e,hP⟩:=source_choice r
  obtain ⟨Q,f,hQ⟩:=source_choice s
  refine ⟨routine P Q e f,fun F=>?_⟩
  rw [source_conjunction,hP,hQ]
  rfl

theorem conjunction (f g : Word→Bool) (hf:BRep f) (hg:BRep g) :
    BRep (fun F=>f F && g F) := by
  obtain ⟨r,hr⟩:=hf
  obtain ⟨s,hs⟩:=hg
  obtain ⟨t,ht⟩:=arbitrary_routines r s
  refine ⟨t,fun F=>?_⟩
  rw [ht]
  change (decisionValue r (mark F) && decisionValue s (mark F))=_
  rw [hr,hs]

#print axioms source_choice
#print axioms source_value
#print axioms target_bound
#print axioms source_conjunction
#print axioms arbitrary_routines
#print axioms conjunction
end ATG.PaperII.PCMConjunctionFull
