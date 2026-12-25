import PaperIIPCMSearchTwin
import PaperIIPCMFullDecode

/-! Actual arbitrary decision to marked one-bit search compiler.
Both physical search work tapes are used by the packed exact-clock
decision simulation. No output is emitted until actual source terminal
or timeout; then two physical append steps emit verdict and marker. -/
namespace ATG.PaperII.PCMBoolWordFull
open PaperI.Native PCMClocked PCMKernelClosure
open PCMClockSplice (Good zeroTape zero_good read_good)
open PCMCutoff (iter iter_add iter_chain)
open PCMTwinEmbed (run shape)

def action (P : PCMDecisionTwin.Spec) (s a w v : Nat) : PCMSearchTwin.Action :=
  if s<P.q then
    let r:=P.action s a w v
    ⟨r.dest,r.inputMove,r.write,r.workMove,r.write2,r.workMove2,0⟩
  else if s=P.q then ⟨P.q+2,1,w,1,v,1,2⟩
  else if s=P.q+1 then ⟨P.q+2,1,w,1,v,1,1⟩
  else ⟨P.q+3,1,w,1,v,1,2⟩

def spec (P : PCMDecisionTwin.Spec) : PCMSearchTwin.Spec where
  q:=P.q+3
  action:=action P
  pos:=by omega
  legal:=by
    intro s a w v hs ha hw hv
    unfold action
    split
    · rename_i h
      obtain ⟨hd,hi,h1,h2,h3,h4⟩:=P.legal s a w v h ha hw hv
      simp [hi,h1,h2,h3,h4];omega
    · split
      · simp [hw,hv]
      · split <;> simp [hw,hv]

def lift (T : Nat) (c : Config) : Config :=
  PCMSearchTwin.cfg T c.state c.inputHead (c.workHeads.getD 0 0) (c.workHeads.getD 1 0)
    (c.workCells.getD 0 []) (c.workCells.getD 1 []) []

theorem lift_cfg (T s h k l : Nat) (A B : List Nat) :
    lift T (PCMDecisionTwin.cfg T s h k l A B)=PCMSearchTwin.cfg T s h k l A B [] := rfl

theorem lift_step (P : PCMDecisionTwin.Spec) (F : Word) (T s h k l : Nat) (A B : List Nat)
    (hs:s<P.q) (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    step .search (some (PCMSearchTwin.code (spec P))) F (lift T (PCMDecisionTwin.cfg T s h k l A B))=
      lift T (step .decision (some (PCMDecisionTwin.code P)) F (PCMDecisionTwin.cfg T s h k l A B)) := by
  rw [lift_cfg,PCMSearchTwin.step_live _ _ _ _ _ _ _ _ _ _ (by simp [spec];omega) hw hv,
    PCMDecisionTwin.step_live _ _ _ _ _ _ _ _ _ hs hw hv,lift_cfg]
  simp [spec,action,hs,appendAction]

def srun (P : PCMDecisionTwin.Spec) (F : Word) (T t : Nat) : Config :=
  iter (step .search (some (PCMSearchTwin.code (spec P))) F)
    (PCMSearchTwin.cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) t

def drun (P : PCMDecisionTwin.Spec) (F : Word) (T t : Nat) : Config :=
  run P F (PCMDecisionTwin.cfg T 0 0 0 0 (zeroTape T) (zeroTape T)) t

theorem mirror (P : PCMDecisionTwin.Spec) (F : Word) (T t : Nat)
    (pre:∀ j<t,(drun P F T j).state<P.q) :
    srun P F T t=lift T (drun P F T t) := by
  induction t with
  | zero=>rfl
  | succ n ih=>
    have hi:=ih (fun j hj=>pre j (by omega))
    obtain ⟨s,h,k,l,A,B,he,hA,hB⟩:=shape P F T 0 0 0 0 (zeroTape T) (zeroTape T) n (zero_good _) (zero_good _)
    change drun P F T n=_ at he
    have hl:=pre n (by omega)
    rw [he] at hl
    change s<P.q at hl
    change step .search (some (PCMSearchTwin.code (spec P))) F (srun P F T n)=
      lift T (step .decision (some (PCMDecisionTwin.code P)) F (drun P F T n))
    rw [hi,he]
    exact lift_step _ _ _ _ _ _ _ _ _ hl (read_good _ _ hA) (read_good _ _ hB)

theorem emit (P : PCMDecisionTwin.Spec) (F : Word) (T s h k l : Nat) (A B : List Nat)
    (hs:P.q≤s) (hs':s≤P.q+1) (hh:h≤F.length+1)
    (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    iter (step .search (some (PCMSearchTwin.code (spec P))) F)
      (PCMSearchTwin.cfg T s h k l A B []) 2=
      PCMSearchTwin.cfg T (spec P).q h k l A B (mark [s==P.q]) := by
  have hstep := PCMSearchTwin.step_live (spec P) F T s h k l A B [] (by simp [spec];omega) hw hv
  have hstep2 (out : Word) := PCMSearchTwin.step_live (spec P) F T (P.q+2) h k l A B out (by simp [spec]) hw hv
  have hstay:moveInput F.length h 1=h:=by simp [moveInput,moveHead,hh]
  have hcase:s=P.q ∨ s=P.q+1:=by omega
  rcases hcase with rfl|rfl
  · simp [spec,action,hstay,moveHead,appendAction] at hstep
    have h2:=hstep2 [true]
    simp [spec,action,show ¬P.q+2<P.q by omega,
      hstay,moveHead,appendAction] at h2
    simp only [iter,spec]
    rw [hstep,h2]
    simp [mark]
  · simp [spec,action,show ¬P.q+1<P.q by omega,hstay,moveHead,appendAction] at hstep
    have h2:=hstep2 [false]
    simp [spec,action,show ¬P.q+2<P.q by omega,
      hstay,moveHead,appendAction] at h2
    simp only [iter,spec]
    rw [hstep,h2]
    rw [show (P.q+1==P.q)=false by apply beq_eq_false_iff_ne.mpr;omega]
    rfl

theorem full_emit (P : PCMDecisionTwin.Spec) (F : Word) (T t : Nat) (b : Bool)
    (hterm:(drun P F T t).state=if b then P.q else P.q+1) :
    ∃ n≤t+2, (srun P F T n).state=(spec P).q ∧ (srun P F T n).output=mark [b] := by
  let E:=fun j=>P.q≤(drun P F T j).state
  have hE:∃ j,E j:=⟨t,by dsimp [E];rw [hterm];split <;> omega⟩
  let j:=Nat.find hE
  have hj:j≤t:=Nat.find_min' hE (by dsimp [E];rw [hterm];split <;> omega)
  have hJ:E j:=Nat.find_spec hE
  have pre:∀ i<j,(drun P F T i).state<P.q:=by
    intro i hi
    have hn:=Nat.find_min hE hi
    dsimp [E] at hn;omega
  have he:drun P F T t=drun P F T j:=by
    unfold drun run
    rw [show t=j+(t-j) by omega,iter_add]
    change iter (step .decision (some (PCMDecisionTwin.code P)) F) (drun P F T j) (t-j)=_
    generalize t-j=k
    induction k with
    | zero=>rfl
    | succ k ih=>rw [iter,ih];exact terminal_frozen hJ
  obtain ⟨s,h,k,l,A,B,hcfg,hA,hB⟩:=shape P F T 0 0 0 0 (zeroTape T) (zeroTape T) j (zero_good _) (zero_good _)
  change drun P F T j=_ at hcfg
  rw [he,hcfg] at hterm
  change s=if b then P.q else P.q+1 at hterm
  have hstay:∀ n,(drun P F T n).inputHead≤F.length+1:=by
    intro n
    induction n with
    | zero=>simp [drun,run,iter,PCMDecisionTwin.cfg]
    | succ n ih =>
      obtain ⟨v,x,k',l',A',B',hx,gA,gB⟩:=shape P F T 0 0 0 0 (zeroTape T) (zeroTape T) n (zero_good _) (zero_good _)
      change drun P F T n=_ at hx
      change (step .decision (some (PCMDecisionTwin.code P)) F (drun P F T n)).inputHead≤_
      rw [hx]
      by_cases hl:v<P.q
      · rw [PCMDecisionTwin.step_live _ _ _ _ _ _ _ _ _ hl (read_good _ _ gA) (read_good _ _ gB)]
        exact moveInput_bound _ _ _
      · rw [terminal_frozen (show (PCMDecisionTwin.code P).q≤(PCMDecisionTwin.cfg T v x k' l' A' B').state by change P.q≤v;omega)]
        rw [hx] at ih
        exact ih
  have hh:=hstay j
  rw [hcfg] at hh
  have hr:=emit P F T s h k l A B (by rw [hterm];split <;> omega) (by rw [hterm];split <;> omega)
    hh (read_good _ _ hA) (read_good _ _ hB)
  have hr' : srun P F T (j+2)=PCMSearchTwin.cfg T (spec P).q h k l A B (mark [s==P.q]) := by
    unfold srun
    rw [iter_add]
    change iter _ (srun P F T j) 2=_
    rw [mirror _ _ _ _ pre,hcfg,lift_cfg]
    exact hr
  refine ⟨j+2,by omega,?_,?_⟩
  · rw [hr'];rfl
  · rw [hr'];change mark [s==P.q]=mark [b]
    rw [hterm];cases b
    · simp only [Bool.false_eq_true,if_false];rw [show (P.q+1==P.q)=false by apply beq_eq_false_iff_ne.mpr;omega]
    · simp

theorem compile_source (P : PCMDecisionFull.Spec) (e : Nat) :
    WRep (fun F=>asBit (decisionValue (PCMFullClockWrapper.routine P e) (mark F))) := by
  let d:=e+1
  let Q:=PCMTwoClockWrapper.spec P d
  refine ⟨PCMSearchTwin.routine (spec Q) (2*d+13),?_⟩
  intro F
  let b:=F.length+2
  let L:=b^d
  let T0:=b^(2*d+13)
  let T:=b^(2*d+14)
  have hb:2≤b:=by dsimp [b];omega
  obtain ⟨hcap,hbound⟩:=PCMFullClockWrapper.wrapper_bound b d hb
  have ht0:2≤T0:=by
    dsimp [T0]
    have h:=Nat.pow_le_pow_right (show 0<b by omega) (show 1≤2*d+13 by omega)
    simp only [Nat.pow_one] at h
    omega
  have ht:T=T0*b:=by dsimp [T,T0];rw [show 2*d+14=(2*d+13)+1 by omega,Nat.pow_succ]
  have hT:2*T0≤T:=by rw [ht,Nat.mul_comm 2 T0];exact Nat.mul_le_mul_left _ hb
  obtain ⟨t,c,htr,hr,hv⟩:=PCMTwoClockWrapper.full_run P d F T (hcap.trans (by omega))
  change t≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1 at htr
  change PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1≤T0 at hbound
  have htr':t+2≤T:=by omega
  let v:Bool:=(PCMSimulatedPrefix.srcRun P F L L).state==P.q
  have hDR:drun Q F T t=c:=by
    rw [PCMDecisionTwin.initial_cfg] at hr
    exact hr
  obtain ⟨n,hn,hs,ho⟩:=full_emit Q F T t v (by rw [hDR,hv];rfl)
  have hnT:n≤T:=hn.trans htr'
  let z:=srun Q F T n
  have hterm:(PCMSearchTwin.code (spec Q)).q≤z.state:=by change (spec Q).q≤z.state;exact Nat.le_of_eq hs.symm
  let f:=step .search (some (PCMSearchTwin.code (spec Q))) F
  let c0:=initial .search (some (PCMSearchTwin.code (spec Q))) T
  have hfreeze:∀ k,iter f z k=z:=by
    intro k
    induction k with
    | zero=>rfl
    | succ k ih=>rw [iter,ih];exact terminal_frozen hterm
  have hh:iter f c0 T=z:=by
    conv_lhs => arg 3;rw [show T=n+(T-n) by omega]
    rw [iter_add]
    have he:iter f c0 n=z:=by
      change iter f (initial .search (some (PCMSearchTwin.code (spec Q))) T) n=z
      rw [PCMSearchTwin.initial_cfg];rfl
    rw [he,hfreeze]
  rw [iter_chain] at hh
  have hp:=ATG.PaperII.Loader.serialize_exact .search (PCMSearchTwin.code (spec Q)) (PCMSearchTwin.code_legal _)
  have ha:actualLast .search (PCMSearchTwin.routine (spec Q) (2*d+13)).code (mark F)
      (PCMSearchTwin.routine (spec Q) (2*d+13)).degree=some (PCMSearchTwin.code (spec Q),z):=by
    simp only [PCMSearchTwin.routine,PCMEnum.Routine.degree,List.length_replicate,actualLast,hp,unmark_mark,Bind.bind,Option.bind]
    exact congrArg (fun u=>some (PCMSearchTwin.code (spec Q),u)) hh
  have hp' := ATG.PaperII.Loader.serialize_exact .decision (PCMDecisionFull.code P) (PCMDecisionFull.code_legal P)
  have hsource : actualLast .decision (PCMFullClockWrapper.routine P e).code (mark F) (PCMFullClockWrapper.routine P e).degree=
      some (PCMDecisionFull.code P,PCMSimulatedPrefix.srcRun P F L L) := by
    simp only [PCMFullClockWrapper.routine,PCMEnum.Routine.degree,List.length_replicate,actualLast,hp',unmark_mark,Bind.bind,Option.bind]
    unfold PCMSimulatedPrefix.srcRun
    rw [iter_chain]
  change searchValue (PCMSearchTwin.routine (spec Q) (2*d+13)) (mark F)=mark [decisionValue (PCMFullClockWrapper.routine P e) (mark F)]
  rw [searchValue,ha,decisionValue,hsource]
  have hz:z.state=(PCMSearchTwin.code (spec Q)).q:=hs
  simp only [hz,beq_self_eq_true,if_true]
  exact ho

theorem arbitrary_routine (r : PCMEnum.Routine) : WRep (fun F=>asBit (decisionRaw r F)) := by
  cases he:parseMarked .decision r.code with
  | none =>
    obtain ⟨s,hs⟩:=compile_source PCMFullDecode.noSpec 0
    refine ⟨s,fun F=>?_⟩
    rw [hs]
    change mark (asBit (decisionValue (PCMFullClockWrapper.routine PCMFullDecode.noSpec 0) (mark F)))=mark (asBit (decisionRaw r F))
    rw [PCMFullDecode.no_value]
    simp [decisionRaw,decisionValue,actualLast,he]
  | some C =>
    obtain ⟨s,hs⟩:=compile_source (PCMFullDecode.decode C (PCMFullDecode.parsed_legal he)) r.degreeWord.length
    refine ⟨s,fun F=>?_⟩
    rw [hs]
    change mark (asBit (decisionValue (PCMFullClockWrapper.routine (PCMFullDecode.decode C (PCMFullDecode.parsed_legal he)) r.degreeWord.length) (mark F)))=mark (asBit (decisionRaw r F))
    rw [PCMFullDecode.decode_value he]
    rfl

/-- Discharges the unrestricted boolWord field of PCMKernelClosure.Kernels. -/
theorem boolWord (f : Word→Bool) (hf:BRep f) : WRep (fun F=>asBit (f F)) := by
  obtain ⟨r,hr⟩:=hf
  obtain ⟨s,hs⟩:=arbitrary_routine r
  refine ⟨s,fun F=>?_⟩
  rw [hs]
  change mark (asBit (decisionValue r (mark F)))=_
  rw [hr]

#print axioms compile_source
#print axioms arbitrary_routine
#print axioms boolWord
#print axioms lift_step
#print axioms emit
#print axioms full_emit
end ATG.PaperII.PCMBoolWordFull
