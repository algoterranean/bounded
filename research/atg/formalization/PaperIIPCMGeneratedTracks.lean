import PaperIIPCMVirtualInput

/-! Actual five-work source phase for generating a read-only input
track pair from the genuine output of a two-work source. Source work
tapes are untouched by finalization. Data bytes 1/2 record genuine
append actions at cells starting at 1. Boundary track begins with
actual left marker1. Only after source acceptance, its final true
marker is replaced by right sentinel0 on data and marker2 on boundary;
both physical heads rewind to left marker. -/
namespace ATG.PaperII.PCMGeneratedTracks
open PaperI.Native PCMDecisionFull
open PCMClockSplice (Good zeroTape zero_good read_good set_good)
open PCMVirtualInput (data boundary)
open PCMCutoff (iter iter_add iter_shift)
abbrev Source:=PCMSearchTwin.Spec

def startBoundary (T : Nat) : List Nat := (zeroTape T).set 0 1
def q (P : Source) := P.q+5

def action (P : Source) (s a w v x y z : Nat) : Action :=
  if s=0 then ⟨1,1,w,1,v,1,x,2,1,2,z,1⟩
  else if s≤P.q then
    let r:=P.action (s-1) a w v
    let dir:=if r.out=0 then 1 else 2
    ⟨r.dest+1,r.inputMove,r.write,r.workMove,r.write2,r.workMove2,
      (if r.out=0 then x else r.out),dir,y,dir,z,1⟩
  else if s=P.q+1 then ⟨P.q+3,1,w,1,v,1,x,0,y,0,z,1⟩
  else if s=P.q+2 then ⟨q P+1,1,w,1,v,1,x,1,y,1,z,1⟩
  else if s=P.q+3 then ⟨P.q+4,1,w,1,v,1,0,1,2,1,z,1⟩
  else if y=1 then ⟨q P,1,w,1,v,1,x,1,y,1,z,1⟩
  else ⟨P.q+4,1,w,1,v,1,x,0,y,0,z,1⟩

def spec (P : Source) : PCMDecisionFull.Spec where
  q:=q P
  action:=action P
  pos:=by unfold q;omega
  legal:=by
    intro s a w v x y z hs ha hw hv hx hy hz
    unfold action
    split
    · simp [q,hw,hv,hx,hz]
    · split
      · rename_i h0 h1
        have hl:s-1<P.q:=by omega
        obtain ⟨hd,hi,h2,h3,h4,h5,ho⟩:=P.legal _ _ _ _ hl ha hw hv
        simp [q,hi,h2,h3,h4,h5,hy,hz]
        split <;> simp [hx,ho] <;> omega
      · split
        · simp [q,hw,hv,hx,hy,hz]
        · split
          · simp [hw,hv,hx,hy,hz]
          · split
            · simp [q,hw,hv,hz]
            · split <;> simp [q,hw,hv,hx,hy,hz]

theorem data_nil (T : Nat) (hT:0<T) : data T []=zeroTape T := by
  unfold data PCMSearchBuffer.buffer zeroTape
  simp only [List.map_nil,List.length_nil,Nat.sub_zero,List.nil_append]
  rw [show T-1+1=T by omega,List.replicate_succ]

theorem data_append (T : Nat) (out : Word) (bit : Bool) (ho:out.length+1≤T) :
    (data T out).set (out.length+1) (PCMSearchBuffer.digit bit)=data T (out++[bit]) := by
  unfold data
  rw [List.set_cons_succ,PCMSearchBuffer.buffer_append _ _ _ (by omega)]

theorem data_marker_erase (T : Nat) (out : Word) (ho:out.length+1≤T) :
    (data T (mark out)).set (out.length+1) 0=data T out := by
  rw [show mark out=out++[true] by rfl,←data_append T out true ho]
  -- The marked last data cell was previously the first zero.
  have h0:(data T out).getD (out.length+1) 0=0:=by
    simp only [data,List.getD_cons_succ]
    exact PCMSearchBuffer.buffer_head _ _ (by omega)
  rw [List.set_set]
  have he:=PCMRight.set_same (data T out) (out.length+1)
  rwa [h0] at he

theorem startBoundary_good (T : Nat) : Good (startBoundary T) :=
  set_good _ _ _ (zero_good _) (by decide)

theorem boundary_finish (T : Nat) (out : Word) (ho:out.length+1≤T) :
    (startBoundary T).set (out.length+1) 2=boundary T out := by
  unfold startBoundary zeroTape boundary
  rw [List.replicate_succ,List.set_cons_zero,List.set_cons_succ]
  congr 1
  have he:List.replicate T 0=List.replicate out.length 0++List.replicate (T-out.length) 0:=by
    rw [←List.replicate_add]
    congr 1
    omega
  rw [he]
  rw [List.set_append_right _ _ (by simp),List.length_replicate,Nat.sub_self]
  have h:T-out.length=(T-1-out.length)+1:=by omega
  rw [h,List.replicate_succ,List.set_cons_zero]
  simp [List.append_assoc]

def lift (T : Nat) (c : Config) : Config :=
  cfg (c.state+1) c.inputHead (c.workHeads.getD 0 0) (c.workHeads.getD 1 0) (c.output.length+1) (c.output.length+1) 0
    (c.workCells.getD 0 []) (c.workCells.getD 1 []) (data T c.output) (startBoundary T) (zeroTape T)

theorem lift_cfg (T s h k l : Nat) (A B : List Nat) (out : Word) :
    lift T (PCMSearchTwin.cfg T s h k l A B out)=
      cfg (s+1) h k l (out.length+1) (out.length+1) 0 A B (data T out) (startBoundary T) (zeroTape T) := rfl

theorem start (P : Source) (F : Word) (T : Nat) (hT:0<T) :
    step .decision (some (code (spec P))) F
      (cfg 0 0 0 0 0 0 0 (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T))=
      lift T (PCMSearchTwin.cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) := by
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by change 0<q P;unfold q;omega)
    (by simp [zeroTape]) (by simp [zeroTape]) (by simp [zeroTape]) (by simp [zeroTape]) (by simp [zeroTape]),lift_cfg]
  simp [spec,action,moveInput,moveHead,startBoundary,data_nil T hT,zeroTape]

theorem step_buffer (P : Source) (F : Word) (T s h k l : Nat) (A B : List Nat) (out : Word)
    (hs:s<P.q) (hw:A.getD k 0<3) (hv:B.getD l 0<3) (ho:out.length+1≤T) :
    step .decision (some (code (spec P))) F (lift T (PCMSearchTwin.cfg T s h k l A B out))=
      lift T (step .search (some (PCMSearchTwin.code P)) F (PCMSearchTwin.cfg T s h k l A B out)) := by
  let r:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
  have hO:r.out<3:=(P.legal s _ _ _ hs (inputSymbol_bound _ _) hw hv).2.2.2.2.2.2
  rw [lift_cfg,step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by change s+1<q P;unfold q;omega) hw hv
    (read_good _ _ (PCMVirtualInput.data_good _ _)) (read_good _ _ (startBoundary_good _)) (read_good _ _ (zero_good _)),
    PCMSearchTwin.step_live _ _ _ _ _ _ _ _ _ _ hs hw hv,lift_cfg]
  simp only [spec,action,show s+1≠0 by omega,if_false,show s+1≤P.q by omega,if_true,Nat.add_sub_cancel]
  change cfg (r.dest+1) (moveInput F.length h r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
    (moveHead (out.length+1) (if r.out=0 then 1 else 2)) (moveHead (out.length+1) (if r.out=0 then 1 else 2)) (moveHead 0 1)
    (A.set k r.write) (B.set l r.write2) ((data T out).set (out.length+1) (if r.out=0 then (data T out).getD (out.length+1) 0 else r.out))
    ((startBoundary T).set (out.length+1) ((startBoundary T).getD (out.length+1) 0))
    ((zeroTape T).set 0 ((zeroTape T).getD 0 0))=
    cfg (r.dest+1) (moveInput F.length h r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
      ((out++appendAction .search r.out).length+1) ((out++appendAction .search r.out).length+1) 0
      (A.set k r.write) (B.set l r.write2) (data T (out++appendAction .search r.out)) (startBoundary T) (zeroTape T)
  rw [PCMRight.set_same,PCMRight.set_same]
  have hc:r.out=0 ∨ r.out=1 ∨ r.out=2:=by omega
  rcases hc with h|h|h
  · simp [h,appendAction,moveHead]
  · have he:(data T out).set (out.length+1) 1=data T (out++[false]):=data_append T out false ho
    simp [h,appendAction,moveHead,he,Nat.add_assoc]
  · have he:(data T out).set (out.length+1) 2=data T (out++[true]):=data_append T out true ho
    simp [h,appendAction,moveHead,he,Nat.add_assoc]

def fRun (P : Source) (F : Word) (T t : Nat) : Config :=
  PCMNormalizeSearch.baseRun P F T t

def gRun (P : Source) (F : Word) (T t : Nat) : Config :=
  iter (step .decision (some (code (spec P))) F) (cfg 0 0 0 0 0 0 0
    (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T)) t

theorem mirror (P : Source) (F : Word) (T t : Nat) (ht:t<T)
    (pre:∀ i<t,(fRun P F T i).state<P.q) :
    gRun P F T (t+1)=lift T (fRun P F T t) ∧ (fRun P F T t).output.length≤t := by
  induction t with
  | zero=>exact ⟨start P F T (by omega),by rfl⟩
  | succ n ih=>
    obtain ⟨hr,ho⟩:=ih (by omega) (fun i hi=>pre i (by omega))
    obtain ⟨s,h,k,l,A,B,out,he,gA,gB⟩:=PCMSearchPhase.shape P F T 0 0 0 0 (zeroTape T) (zeroTape T) [] n (zero_good _) (zero_good _)
    change fRun P F T n=_ at he
    have hl:=pre n (by omega)
    rw [he] at hl ho
    change s<P.q at hl
    change out.length≤n at ho
    let r:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
    refine ⟨?_,?_⟩
    · change step .decision (some (code (spec P))) F (gRun P F T (n+1))=
        lift T (step .search (some (PCMSearchTwin.code P)) F (fRun P F T n))
      rw [hr,he]
      exact step_buffer _ _ _ _ _ _ _ _ _ _ hl (read_good _ _ gA) (read_good _ _ gB) (by omega)
    · change (step .search (some (PCMSearchTwin.code P)) F (fRun P F T n)).output.length≤n+1
      rw [he,PCMSearchTwin.step_live _ _ _ _ _ _ _ _ _ _ hl (read_good _ _ gA) (read_good _ _ gB)]
      change (out++appendAction .search r.out).length≤n+1
      rw [List.length_append];have:=PCMSearchBuffer.append_bound r.out;omega

#print axioms data_marker_erase
#print axioms boundary_finish
#print axioms step_buffer
#print axioms mirror
end ATG.PaperII.PCMGeneratedTracks
