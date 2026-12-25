import PaperIConventionalNativePlan
import PaperIConventionalBoundaries
import PNP.TM.Subroutine

/-! One finite actual PNP control for the six-track simulator, with
explicit finite dispatch at sweep boundaries. Only native finite state,
six scanned symbols, six origin flags, six carry flags and fixed phase
digits enter the controller. This definition operates on a prepared grid;
the proof of the complete iteration and fresh-input setup is separate. -/
namespace PaperI.ConventionalTrack
open PNP.TM PNP.TM.SegmentScan
open PaperI.Native
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

abbrev FullState (q:Nat) := Fin (q+2) × Mem × Carry × Carry × Fin 6 × Fin 4 × Fin 6
def packFull (q:Nat) : FullState q ≃ Fin (Fintype.card (FullState q)) := Fintype.equivFin _
def zeroMem : Mem := fun _=>0
def zeroCarry : Carry := fun _=>false
def fullState {q:Nat} (s:Fin (q+2)) (m:Mem) (o c:Carry) (j:Fin 6) (p:Fin 4) (tag:Fin 6) :=
  packFull q (s,m,o,c,j,p,tag)

def readEmbed {q:Nat} (s:Fin (q+2)) (o c:Carry) (v:Fin (Fintype.card ReadState)) :=
  let (m,j,p):=packRead.symm v
  fullState s m o c j p 0

def sweepEmbed {q:Nat} (s:Fin (q+2)) (m:Mem) (o:Carry) (tag:Fin 6)
    (v:Fin (Fintype.card FwdState)) :=
  let (c,j,p):=packFwd.symm v
  fullState s m o c j p tag

def liftTransition {n d:Nat} (embed:Fin n→Fin d) (r:Transition n) : Transition d :=
  ⟨Subroutine.mapState embed MachineState.halted r.nextState,r.write,r.move⟩

def nextSource (C:Code) (s:Fin (C.q+2)) (m:Mem) : Fin (C.q+2) :=
  ⟨(rowFromMemory C s.val m).dest%(C.q+2),Nat.mod_lt _ (by omega)⟩

def fullAction (C:Code) (s:Fin (C.q+2)) (m:Mem) (o c:Carry) (j:Fin 6) (p:Fin 4)
    (tag:Fin 6) (sym:Symbol) : Transition (Fintype.card (FullState C.q)) :=
  let r:=rowFromMemory C s.val m
  if tag=0 then
    if s.val≥C.q then ⟨.halted (if s.val=C.q then .accept else .reject),sym,.stay⟩
    else if p=3 then
      ⟨.running (fullState s m o zeroCarry 5 0 1),sym,.left⟩
    else liftTransition (readEmbed s o c) (readMachine.transition (readState m j p) sym)
  else if tag=1 then
    if p=3 then
      ⟨.running (fullState s m c zeroCarry 0 0 2),sym,.right⟩
    else liftTransition (sweepEmbed s m o 1) ((backMachine zeroCarry).transition (fwdState c j p) sym)
  else if tag=2 then ⟨.running (fullState s m o zeroCarry 0 0 3),sym,.right⟩
  else if tag=3 then
    if p=3 then
      ⟨.running (fullState s m o zeroCarry 5 0 4),sym,.left⟩
    else liftTransition (sweepEmbed s m o 3) ((fwdMachine (actualPlan r m)).transition (fwdState c j p) sym)
  else if tag=4 then
    if p=3 then
      ⟨.running (fullState (nextSource C s m) zeroMem zeroCarry zeroCarry 0 0 5),sym,.right⟩
    else liftTransition (sweepEmbed s m o 4) ((backMachine (actualLeft r o)).transition (fwdState c j p) sym)
  else ⟨.running (fullState s zeroMem zeroCarry zeroCarry 0 0 0),sym,.right⟩

def fullMachine (C:Code) : TM (Fintype.card (FullState C.q)) where
  start:=fullState ⟨0,by omega⟩ zeroMem zeroCarry zeroCarry 0 0 0
  transition k sym:=let (s,m,o,c,j,p,tag):= (packFull C.q).symm k
                    fullAction C s m o c j p tag sym

theorem full_transition (C:Code) (s:Fin (C.q+2)) (m:Mem) (o c:Carry) (j:Fin 6) (p:Fin 4)
    (tag:Fin 6) (sym:Symbol) :
    (fullMachine C).transition (fullState s m o c j p tag) sym=fullAction C s m o c j p tag sym := by
  simp [fullMachine,fullState]

theorem readEmbed_exact {q:Nat} (s:Fin (q+2)) (m:Mem) (o c:Carry) (j:Fin 6) (p:Fin 4) :
    readEmbed s o c (readState m j p)=fullState s m o c j p 0 := by
  simp [readEmbed,readState]

theorem sweepEmbed_exact {q:Nat} (s:Fin (q+2)) (m:Mem) (o c:Carry) (tag:Fin 6) (j:Fin 6) (p:Fin 4) :
    sweepEmbed s m o tag (fwdState c j p)=fullState s m o c j p tag := by
  simp [sweepEmbed,fwdState]

theorem read_active_embed (C:Code) (s:Fin (C.q+2)) (hs:s.val<C.q) (o c:Carry)
    (a:Fin (Fintype.card ReadState)) (sym:Symbol) (b:Fin (Fintype.card ReadState))
    (h:(readMachine.transition a sym).nextState=.running b) :
    (fullMachine C).transition (readEmbed s o c a) sym=
      ⟨.running (readEmbed s o c b),(readMachine.transition a sym).write,(readMachine.transition a sym).move⟩ := by
  generalize he:packRead.symm a=z
  obtain ⟨m,j,p⟩:=z
  have ha:a=readState m j p:=(packRead.apply_symm_apply a).symm.trans (congrArg packRead he)
  subst a
  have hp:p≠3:=by
    intro h3;subst p
    simp [read_transition,readAction] at h
  rw [readEmbed_exact,full_transition]
  simp [fullAction,Nat.not_le_of_gt hs,hp,liftTransition,h,Subroutine.mapState]

theorem back_inactive_embed (C:Code) (s:Fin (C.q+2)) (m:Mem) (o:Carry)
    (a:Fin (Fintype.card FwdState)) (sym:Symbol) (b:Fin (Fintype.card FwdState))
    (h:((backMachine zeroCarry).transition a sym).nextState=.running b) :
    (fullMachine C).transition (sweepEmbed s m o 1 a) sym=
      ⟨.running (sweepEmbed s m o 1 b),((backMachine zeroCarry).transition a sym).write,
        ((backMachine zeroCarry).transition a sym).move⟩ := by
  generalize he:packFwd.symm a=z
  obtain ⟨c,j,p⟩:=z
  have ha:a=fwdState c j p:=(packFwd.apply_symm_apply a).symm.trans (congrArg packFwd he)
  subst a
  have hp:p≠3:=by
    intro h3;subst p
    simp [back_transition,backAction] at h
  rw [sweepEmbed_exact,full_transition]
  simp [fullAction,hp,liftTransition,h,Subroutine.mapState]

theorem forward_embed (C:Code) (s:Fin (C.q+2)) (m:Mem) (o:Carry)
    (a:Fin (Fintype.card FwdState)) (sym:Symbol) (b:Fin (Fintype.card FwdState))
    (h:((fwdMachine (actualPlan (rowFromMemory C s.val m) m)).transition a sym).nextState=.running b) :
    (fullMachine C).transition (sweepEmbed s m o 3 a) sym=
      ⟨.running (sweepEmbed s m o 3 b),((fwdMachine (actualPlan (rowFromMemory C s.val m) m)).transition a sym).write,
        ((fwdMachine (actualPlan (rowFromMemory C s.val m) m)).transition a sym).move⟩ := by
  generalize he:packFwd.symm a=z
  obtain ⟨c,j,p⟩:=z
  have ha:a=fwdState c j p:=(packFwd.apply_symm_apply a).symm.trans (congrArg packFwd he)
  subst a
  have hp:p≠3:=by
    intro h3;subst p
    simp [fwd_transition,fwdAction] at h
  rw [sweepEmbed_exact,full_transition]
  simp [fullAction,hp,liftTransition,h,Subroutine.mapState]

theorem backward_embed (C:Code) (s:Fin (C.q+2)) (m:Mem) (o:Carry)
    (a:Fin (Fintype.card FwdState)) (sym:Symbol) (b:Fin (Fintype.card FwdState))
    (h:((backMachine (actualLeft (rowFromMemory C s.val m) o)).transition a sym).nextState=.running b) :
    (fullMachine C).transition (sweepEmbed s m o 4 a) sym=
      ⟨.running (sweepEmbed s m o 4 b),((backMachine (actualLeft (rowFromMemory C s.val m) o)).transition a sym).write,
        ((backMachine (actualLeft (rowFromMemory C s.val m) o)).transition a sym).move⟩ := by
  generalize he:packFwd.symm a=z
  obtain ⟨c,j,p⟩:=z
  have ha:a=fwdState c j p:=(packFwd.apply_symm_apply a).symm.trans (congrArg packFwd he)
  subst a
  have hp:p≠3:=by
    intro h3;subst p
    simp [back_transition,backAction] at h
  rw [sweepEmbed_exact,full_transition]
  simp [fullAction,hp,liftTransition,h,Subroutine.mapState]

#print axioms full_transition
#print axioms readEmbed_exact
#print axioms sweepEmbed_exact
#print axioms read_active_embed
#print axioms back_inactive_embed
#print axioms forward_embed
#print axioms backward_embed
end
end PaperI.ConventionalTrack
