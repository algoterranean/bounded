import PaperIIPCMSearchDecode
import PaperIIPCMConjunctionFull

/-! Actual clock-synchronous native search-to-decision buffering.
Every source append action is stored on a third write/read work tape,
not emitted to the physical search stream before source acceptance.
Data trits are 1/2 for false/true and zero for the untouched suffix.
The target decision source executes one transition per source transition,
with identical q, state, input head, and both genuine work tapes. -/
namespace ATG.PaperII.PCMSearchBuffer
open PaperI.Native PCMDecisionFull
open PCMClockSplice (Good zeroTape zero_good read_good set_good)
open PCMCutoff (iter iter_add)
abbrev Source:=PCMSearchTwin.Spec

def digit (b : Bool) : Nat := if b then 2 else 1

def buffer (L : Nat) (out : Word) : List Nat :=
  out.map digit ++ List.replicate (L+1-out.length) 0

theorem buffer_length (L : Nat) (out : Word) (h:out.length≤L+1) :
    (buffer L out).length=L+1 := by simp [buffer];omega

theorem buffer_head (L : Nat) (out : Word) (_h:out.length≤L) :
    (buffer L out).getD out.length 0=0 := by
  unfold buffer
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp),List.length_map,Nat.sub_self]
  simp

theorem buffer_data (L : Nat) (out : Word) (i : Nat) (hi:i<out.length) :
    (buffer L out).getD i 0=digit (out.getD i false) := by
  unfold buffer
  rw [List.getD_append _ _ _ _ (by simp;exact hi)]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

theorem buffer_zero (L : Nat) (out : Word) (i : Nat) (hi : out.length ≤ i) :
    (buffer L out).getD i 0=0 := by
  unfold buffer
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp;exact hi),List.length_map]
  simp

theorem buffer_good (L : Nat) (out : Word) : Good (buffer L out) := by
  intro u hu
  unfold buffer at hu
  rcases List.mem_append.mp hu with hm|hz
  · obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hm
    cases b <;> decide
  · have he:=List.eq_of_mem_replicate hz
    omega

theorem buffer_append (L : Nat) (out : Word) (b : Bool) (h:out.length≤L) :
    (buffer L out).set out.length (digit b)=buffer L (out++[b]) := by
  unfold buffer
  rw [List.set_append_right _ _ (by simp),List.length_map,Nat.sub_self]
  have hrep:L+1-out.length=(L-out.length)+1:=by omega
  rw [hrep,List.replicate_succ,List.set_cons_zero]
  simp [List.map_append,show L+1-(out.length+1)=L-out.length by omega]

def action (P : Source) (s a w v x _y _z : Nat) : Action :=
  let r:=P.action s a w v
  ⟨r.dest,r.inputMove,r.write,r.workMove,r.write2,r.workMove2,
    (if r.out=0 then x else r.out),(if r.out=0 then 1 else 2),0,1,0,1⟩

def spec (P : Source) : PCMDecisionFull.Spec where
  q:=P.q
  action:=action P
  pos:=P.pos
  legal:=by
    intro s a w v x y z hs ha hw hv hx hy hz
    obtain ⟨hd,hi,h1,h2,h3,h4,ho⟩:=P.legal s a w v hs ha hw hv
    simp [action,hd,hi,h1,h2,h3,h4]
    split <;> simp [hx,ho]

def lift (L : Nat) (c : Config) : Config :=
  cfg c.state c.inputHead (c.workHeads.getD 0 0) (c.workHeads.getD 1 0) c.output.length 0 0
    (c.workCells.getD 0 []) (c.workCells.getD 1 []) (buffer L c.output) (zeroTape L) (zeroTape L)

theorem lift_cfg (L s h k l : Nat) (A B : List Nat) (out : Word) :
    lift L (PCMSearchTwin.cfg L s h k l A B out)=
      cfg s h k l out.length 0 0 A B (buffer L out) (zeroTape L) (zeroTape L) := rfl

theorem step_buffer (P : Source) (F : Word) (L s h k l : Nat) (A B : List Nat) (out : Word)
    (hs:s<P.q) (hw:A.getD k 0<3) (hv:B.getD l 0<3) (ho:out.length≤L) :
    step .decision (some (code (spec P))) F (lift L (PCMSearchTwin.cfg L s h k l A B out))=
      lift L (step .search (some (PCMSearchTwin.code P)) F (PCMSearchTwin.cfg L s h k l A B out)) := by
  let r:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
  have hO:r.out<3:=(P.legal s _ _ _ hs (inputSymbol_bound _ _) hw hv).2.2.2.2.2.2
  have h0:(buffer L out).getD out.length 0=0:=buffer_head _ _ ho
  rw [lift_cfg,step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hw hv (by rw [h0];decide)
    (by simp [zeroTape]) (by simp [zeroTape]),
    PCMSearchTwin.step_live _ _ _ _ _ _ _ _ _ _ hs hw hv,lift_cfg]
  have hc:r.out=0 ∨ r.out=1 ∨ r.out=2:=by omega
  change cfg r.dest (moveInput F.length h r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
    (moveHead out.length (if r.out=0 then 1 else 2)) (moveHead 0 1) (moveHead 0 1)
    (A.set k r.write) (B.set l r.write2) ((buffer L out).set out.length (if r.out=0 then (buffer L out).getD out.length 0 else r.out))
    ((zeroTape L).set 0 0) ((zeroTape L).set 0 0)=
      cfg r.dest (moveInput F.length h r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
        (out++appendAction .search r.out).length 0 0 (A.set k r.write) (B.set l r.write2)
        (buffer L (out++appendAction .search r.out)) (zeroTape L) (zeroTape L)
  have hzset:(zeroTape L).set 0 0=zeroTape L:=by
    have z:(zeroTape L).getD 0 0=0:=by simp [zeroTape]
    have he:=PCMRight.set_same (zeroTape L) 0
    rw [z] at he
    exact he
  rw [hzset]
  -- The physical source action is 0/no append, 1/false or 2/true.
  rcases hc with h|h|h
  · simp [h,appendAction,moveHead]
  · have he : (buffer L out).set out.length 1=buffer L (out++[false]):=buffer_append L out false ho
    simp [h,appendAction,moveHead,he]
  · have he : (buffer L out).set out.length 2=buffer L (out++[true]):=buffer_append L out true ho
    simp [h,appendAction,moveHead,he]

def srun (P : Source) (F : Word) (L t : Nat) : Config :=
  iter (step .search (some (PCMSearchTwin.code P)) F) (initial .search (some (PCMSearchTwin.code P)) L) t

def drun (P : Source) (F : Word) (L t : Nat) : Config :=
  PCMSimulatedPrefix.srcRun (spec P) F L t

theorem append_bound (a : Nat) : (appendAction .search a).length≤1 := by
  simp [appendAction];split <;> simp

theorem exact_buffer (P : Source) (F : Word) (L t : Nat) (ht:t≤L) :
    ∃ s h k l A B out,srun P F L t=PCMSearchTwin.cfg L s h k l A B out ∧
      drun P F L t=lift L (srun P F L t) ∧ out.length≤t ∧ Good A ∧ Good B := by
  induction t with
  | zero =>
    refine ⟨0,0,0,0,zeroTape L,zeroTape L,[],?_,?_,by simp,zero_good _,zero_good _⟩
    · unfold srun;rw [iter,PCMSearchTwin.initial_cfg];rfl
    · unfold drun PCMSimulatedPrefix.srcRun srun
      rw [iter,iter,initial_cfg,PCMSearchTwin.initial_cfg]
      rfl
  | succ n ih =>
    obtain ⟨s,h,k,l,A,B,out,he,hr,ho,gA,gB⟩:=ih (by omega)
    by_cases hl:s<P.q
    · let r:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
      obtain ⟨hd,hi,h1,h2,h3,h4,hO⟩:=P.legal s _ _ _ hl (inputSymbol_bound _ _) (read_good _ _ gA) (read_good _ _ gB)
      refine ⟨r.dest,moveInput F.length h r.inputMove,moveHead k r.workMove,moveHead l r.workMove2,
        A.set k r.write,B.set l r.write2,out++appendAction .search r.out,?_,?_,?_,set_good _ _ _ gA h1,set_good _ _ _ gB h3⟩
      · change step .search (some (PCMSearchTwin.code P)) F (srun P F L n)=_
        rw [he,PCMSearchTwin.step_live _ _ _ _ _ _ _ _ _ _ hl (read_good _ _ gA) (read_good _ _ gB)]
      · change step .decision (some (code (spec P))) F (drun P F L n)=
          lift L (step .search (some (PCMSearchTwin.code P)) F (srun P F L n))
        rw [hr,he]
        exact step_buffer _ _ _ _ _ _ _ _ _ _ hl (read_good _ _ gA) (read_good _ _ gB) (by omega)
      · rw [List.length_append];have:=append_bound r.out;omega
    · have hsF:step .search (some (PCMSearchTwin.code P)) F (srun P F L n)=srun P F L n:=
        terminal_frozen (by rw [he];change P.q≤s;omega)
      have hdF:step .decision (some (code (spec P))) F (drun P F L n)=drun P F L n:=
        terminal_frozen (by rw [hr,he,lift_cfg];change P.q≤s;omega)
      refine ⟨s,h,k,l,A,B,out,?_,?_,by omega,gA,gB⟩
      · change step .search (some (PCMSearchTwin.code P)) F (srun P F L n)=_
        rw [hsF,he]
      · change step .decision (some (code (spec P))) F (drun P F L n)=
          lift L (step .search (some (PCMSearchTwin.code P)) F (srun P F L n))
        rw [hdF,hsF,hr]

#print axioms buffer_append
#print axioms step_buffer
#print axioms exact_buffer
end ATG.PaperII.PCMSearchBuffer
