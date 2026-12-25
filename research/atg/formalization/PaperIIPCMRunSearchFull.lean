import PaperIIPCMSearchSuffix
import PaperIIPCMRemaining1048

/-! Complete unrestricted actual runSearch kernel. A legal native
search source is decoded, its exact old clock runs in the actual
two-work stopped buffer compiler, and the actual combined suffix emits
its genuine raw output plus one marker iff accepted. Source rejection
or timeout emits exactly the marker without any speculative bits.
Malformed code is handled by a genuine immediate marker transducer. -/
namespace ATG.PaperII.PCMRunSearchFull
open PaperI.Native PCMClocked PCMKernelClosure
open PCMClockSplice (Good zeroTape zero_good tape_good)
open PCMFiveSector (offset)
open PCMSearchWrapper (srun drun)
open PCMCutoff (iter iter_add iter_chain)
abbrev Source:=PCMSearchTwin.Spec

theorem cap_bound (b d : Nat) (hb:2≤b) :
    let L:=b^d
    let T:=b^(2*d+14)
    offset 0 L 5≤T ∧
      PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1+6*L+15≤T := by
  intro L T
  let T0:=b^(2*d+13)
  obtain ⟨hc,ht⟩:=PCMFullClockWrapper.wrapper_bound b d hb
  change offset 0 L 5≤T0 at hc
  change PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1≤T0 at ht
  have hT:2*T0≤T:=by
    dsimp [T,T0]
    rw [show 2*d+14=(2*d+13)+1 by omega,Nat.pow_succ,Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ hb
  have h6:6*L+15≤T0:=by unfold offset at hc;omega
  exact ⟨by omega,by omega⟩

theorem source_value (P : Source) (e : Nat) (F : Word) :
    let L:=(F.length+2)^(e+1)
    let c:=PCMSearchBuffer.srun P F L L
    searchValue (PCMSearchTwin.routine P e) (mark F)=if c.state==P.q then c.output else [] := by
  intro L c
  have hp:=ATG.PaperII.Loader.serialize_exact .search (PCMSearchTwin.code P) (PCMSearchTwin.code_legal P)
  have ha:actualLast .search (PCMSearchTwin.routine P e).code (mark F) (PCMSearchTwin.routine P e).degree=
      some (PCMSearchTwin.code P,c) := by
    simp only [PCMSearchTwin.routine,PCMEnum.Routine.degree,List.length_replicate,actualLast,hp,unmark_mark,Bind.bind,Option.bind]
    unfold c PCMSearchBuffer.srun
    rw [iter_chain]
  rw [searchValue,ha]
  rfl

theorem cfg2_decision_state (M : Bool) (T s h k l : Nat) (A B : List Nat) :
    (PCMReuseTwin.cfg2 M T s h k l A B).state=s := by cases M <;> rfl
theorem cfg2_decision_input (M : Bool) (T s h k l : Nat) (A B : List Nat) :
    (PCMReuseTwin.cfg2 M T s h k l A B).inputHead=h := by cases M <;> rfl
theorem cfg2_search_state (M : Bool) (T s h k l : Nat) (A B : List Nat) (out : Word) :
    (PCMSearchPhase.cfg2 M T s h k l A B out).state=s := by cases M <;> rfl
theorem cfg2_search_output (M : Bool) (T s h k l : Nat) (A B : List Nat) (out : Word) :
    (PCMSearchPhase.cfg2 M T s h k l A B out).output=out := by cases M <;> rfl

theorem full_run (P : Source) (d : Nat) (F : Word) (T : Nat)
    (hT:offset 0 ((F.length+2)^d) 5≤T) :
    let b:=F.length+2
    let L:=b^d
    let c:=PCMSearchBuffer.srun P F L L
    let Q:=PCMTwoClockWrapper.spec (PCMSearchBuffer.spec P) d
    let M:=PCMTwoClockWrapper.swap d
    ∃ n z,n≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1+6*L+15 ∧
      srun Q M F T n=z ∧ z.state=PCMSearchWrapper.q Q ∧
      z.output=mark (if c.state==P.q then c.output else []) := by
  intro b L c Q M
  let v:Bool:=c.state==P.q
  let s:=if v then Q.q else Q.q+1
  obtain ⟨t,k,A,ht,ho,hr,S0,S1,S2⟩:=PCMBufferedWrapper.actual_buffered_run P d F T hT
  change t≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1 at ht
  change iter (step .decision (some (PCMDecisionTwin.code Q)) F) (initial .decision (some (PCMDecisionTwin.code Q)) T) t=
    PCMReuseTwin.cfg2 M T s c.inputHead 0 k A (PCMRight.tape T L) at hr
  have hrun:drun Q F T t=PCMReuseTwin.cfg2 M T s c.inputHead 0 k A (PCMRight.tape T L):=by
    rw [PCMDecisionTwin.initial_cfg] at hr
    exact hr
  have hterm:Q.q≤(drun Q F T t).state:=by
    rw [hrun,cfg2_decision_state]
    dsimp [s];split <;> omega
  obtain ⟨n,hn,hstart⟩:=PCMSearchWrapper.decisionUntil Q M F T t hterm
  rw [hrun,PCMSearchWrapper.lift_orientation] at hstart
  obtain ⟨s',h',k',l',A',B',hshape,hs',hh',gA',gB'⟩:=PCMQuadConjunction.shape_bound Q F T t
  change drun Q F T t=_ at hshape
  have hh:c.inputHead≤F.length+1:=by
    have hh1:(drun Q F T t).inputHead≤F.length+1:=by rw [hshape];exact hh'
    rw [hrun,cfg2_decision_input] at hh1
    exact hh1
  let B:=PCMRight.tape T L
  have gB:Good B:=tape_good T L
  have gA:Good A:=S0.good
  by_cases hv:v=true
  · have hstate:s=Q.q:=by simp [s,hv]
    have hstart':srun Q M F T n=PCMSearchPhase.cfg2 M T Q.q c.inputHead 0 k A B []:=by rw [hstart,hstate]
    obtain ⟨u,hu,huRun⟩:=PCMSearchSuffix.acceptSuffix Q M F T L c.inputHead k A B c.output
      (c.workHeads.getD 0 0) (c.workHeads.getD 1 0) (fun j=>(c.workCells.getD 0 []).getD j 0)
      (fun j=>(c.workCells.getD 1 []).getD j 0) hh gB ho S0 S1 S2
    let z:=PCMSearchPhase.cfg2 M T (PCMSearchWrapper.q Q) c.inputHead (PCMVirtualSector.cell (offset 0 L 2) c.output.length) k A B (mark c.output)
    have hz:srun Q M F T (n+u)=z:=by
      unfold srun
      rw [iter_add]
      change iter _ (srun Q M F T n) u=_
      rw [hstart'];exact huRun
    refine ⟨n+u,z,by change c.output.length≤L at ho;omega,hz,?_,?_⟩
    · exact cfg2_search_state _ _ _ _ _ _ _ _ _
    · rw [cfg2_search_output]
      have hv' : (c.state==P.q)=true := hv
      rw [hv'];rfl
  · have hstate:s=Q.q+1:=by simp [s,hv]
    have hstart':srun Q M F T n=PCMSearchPhase.cfg2 M T (Q.q+1) c.inputHead 0 k A B []:=by rw [hstart,hstate]
    let z:=PCMSearchPhase.cfg2 M T (PCMSearchWrapper.q Q) c.inputHead 0 k A B (mark [])
    have hz:srun Q M F T (n+1)=z:=by
      change step .search (some (PCMSearchTwin.code (PCMSearchWrapper.spec Q M))) F (srun Q M F T n)=_
      rw [hstart']
      exact PCMSearchWrapper.fail Q M F T c.inputHead 0 k A B hh gA gB
    refine ⟨n+1,z,by omega,hz,?_,?_⟩
    · exact cfg2_search_state _ _ _ _ _ _ _ _ _
    · rw [cfg2_search_output]
      have hv' : ¬ ((c.state==P.q)=true) := hv
      rw [if_neg hv']

def routine (P : Source) (e : Nat) : PCMEnum.Routine :=
  PCMSearchTwin.routine (PCMSearchWrapper.spec (PCMTwoClockWrapper.spec (PCMSearchBuffer.spec P) (e+1))
    (PCMTwoClockWrapper.swap (e+1))) (2*(e+1)+13)

theorem actualLast_routine (R : PCMSearchTwin.Spec) (a : Nat) (F : Word) :
    let T:=(F.length+2)^(a+1)
    actualLast .search (PCMSearchTwin.routine R a).code (mark F) (PCMSearchTwin.routine R a).degree=
      some (PCMSearchTwin.code R,iter (step .search (some (PCMSearchTwin.code R)) F) (initial .search (some (PCMSearchTwin.code R)) T) T) := by
  intro T
  have hp:=ATG.PaperII.Loader.serialize_exact .search (PCMSearchTwin.code R) (PCMSearchTwin.code_legal R)
  simp only [PCMSearchTwin.routine,PCMEnum.Routine.degree,List.length_replicate,actualLast,hp,unmark_mark,Bind.bind,Option.bind]
  rw [iter_chain]

set_option maxHeartbeats 1000000 in
theorem compile_source (P : Source) (e : Nat) (F : Word) :
    searchValue (routine P e) (mark F)=mark (searchValue (PCMSearchTwin.routine P e) (mark F)) := by
  let d:=e+1
  let b:=F.length+2
  let L:=b^d
  let T:=b^(2*d+14)
  let Q:=PCMTwoClockWrapper.spec (PCMSearchBuffer.spec P) d
  let M:=PCMTwoClockWrapper.swap d
  let R:=PCMSearchWrapper.spec Q M
  have hb:2≤b:=by dsimp [b];omega
  obtain ⟨hcap,hbound⟩:=cap_bound b d hb
  obtain ⟨n,z,hn,hr,hs,ho⟩:=full_run P d F T hcap
  change n≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1+6*L+15 at hn
  change PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1+6*L+15≤T at hbound
  have hnT:n≤T:=hn.trans hbound
  have hterm:(PCMSearchTwin.code R).q≤z.state:=by change R.q≤z.state;exact Nat.le_of_eq hs.symm
  let f:=step .search (some (PCMSearchTwin.code R)) F
  let c0:=initial .search (some (PCMSearchTwin.code R)) T
  have hrun:iter f c0 n=z:=by unfold c0;rw [PCMSearchTwin.initial_cfg];exact hr
  have hfreeze:∀ k,iter f z k=z:=by
    intro k;induction k with
    | zero=>rfl
    | succ k ih=>rw [iter,ih];exact terminal_frozen hterm
  have hfull:iter f c0 T=z:=by
    conv_lhs => arg 3;rw [show T=n+(T-n) by omega]
    rw [iter_add,hrun,hfreeze]
  have hR:routine P e=PCMSearchTwin.routine R (2*d+13):=rfl
  have ha:actualLast .search (routine P e).code (mark F) (routine P e).degree=some (PCMSearchTwin.code R,z):=by
    rw [hR,actualLast_routine]
    change some (PCMSearchTwin.code R,iter f c0 T)=some (PCMSearchTwin.code R,z)
    rw [hfull]
  rw [searchValue,ha,source_value]
  have hz:z.state=(PCMSearchTwin.code R).q:=hs
  simp only [hz,beq_self_eq_true,if_true]
  exact ho

def onlyMarker : PCMStreaming.Spec where
  q:=1
  action:=fun _ _=>⟨1,1,2⟩
  pos:=by decide
  legal:=by intro s a hs ha;simp

theorem onlyMarker_value (F : Word) :
    searchValue (PCMStreaming.routine onlyMarker 0) (mark F)=mark [] := by
  apply PCMStreaming.routine_correct _ _ _ _ 1 0 (by simp)
  simp only [PCMCutoff.iter]
  rw [PCMStreaming.step_live _ _ _ _ _ _ (by decide)]
  simp [onlyMarker,moveInput,moveHead,appendAction,mark]

/-- The complete unrestricted runSearch field of PCMKernelClosure.Kernels. -/
theorem runSearch (r : PCMEnum.Routine) : WRep (searchRaw r) := by
  cases he:parseMarked .search r.code with
  | none =>
    refine ⟨PCMStreaming.routine onlyMarker 0,fun F=>?_⟩
    rw [onlyMarker_value]
    simp [searchRaw,searchValue,actualLast,he]
  | some C =>
    let P:=PCMSearchDecode.decode C (PCMSearchDecode.parsed_legal he)
    let e:=r.degreeWord.length
    refine ⟨routine P e,fun F=>?_⟩
    rw [compile_source]
    change mark (searchValue (PCMSearchTwin.routine P e) (mark F))=mark (searchValue r (mark F))
    rw [PCMSearchDecode.decode_value he]

#print axioms cap_bound
#print axioms source_value
#print axioms full_run
#print axioms compile_source
#print axioms onlyMarker_value
#print axioms runSearch
end ATG.PaperII.PCMRunSearchFull
