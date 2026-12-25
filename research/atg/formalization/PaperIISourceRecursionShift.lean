import PaperIISourceGeneratorWire
import PaperIISourceVirtualPhysical
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.SourceRecursionShift
open PaperI.Native PCMDecisionFull PCMSearchBuffer
open PCMClockSplice (Good zeroTape read_good)
open SourceVirtualInput (inputTape originTape symbol vMove symbol_exact symbol_bound move_exact input_good origin_good input_length origin_length stay)
open SourceGeneratorWire (input_append input_head)
abbrev Search:=PCMSearchTwin.Spec
abbrev DSpec:=PCMDecisionFull.Spec

/-- Alternating roles of actual packed virtual sectors 2 and 4.
The next output writes directly in the SHIFTED input encoding. The
old immutable input stays untouched in its own sector. A one-step
initial phase moves the blank output head from 0 to 1. -/
def action (P:Search) (M:Bool) (s _ w v a z o:Nat):Action :=
  if s=0 then
    if M then ⟨1,1,w,1,v,1,a,2,z,1,o,1⟩
    else ⟨1,1,w,1,v,1,a,1,z,1,o,2⟩
  else
    let b:=symbol (if M then o else a) z
    let r:=P.action (s-1) b w v
    let m:=vMove b r.inputMove
    let n:=if r.out=0 then 1 else 2
    if M then ⟨1+r.dest,1,r.write,r.workMove,r.write2,r.workMove2,
      (if r.out=0 then a else r.out),n,z,m,o,m⟩
    else ⟨1+r.dest,1,r.write,r.workMove,r.write2,r.workMove2,
      a,m,z,m,(if r.out=0 then o else r.out),n⟩

def spec (P:Search) (M:Bool):DSpec where
  q:=P.q+1
  action:=action P M
  pos:=by omega
  legal:=by
    intro s i w v a z o hs hi hw hv ha hz ho
    by_cases hs0:s=0
    · subst s;cases M <;> simp [action,hw,hv,ha,hz,ho]
    · have hh:s-1<P.q:=by omega
      cases M
      · let r:=P.action (s-1) (symbol a z) w v
        obtain ⟨hd,hi,h1,h2,h3,h4,h5⟩:=P.legal _ _ _ _ hh (symbol_bound _ _ ha) hw hv
        have hm:vMove (symbol a z) r.inputMove<3:=by
          unfold vMove
          split
          · decide
          · exact hi
        have hn:(if r.out=0 then 1 else 2)<3:=by split <;> decide
        have hout:(if r.out=0 then o else r.out)<3:=by split <;> assumption
        have hdest:1+r.dest≤P.q+1+1:=by dsimp [r];omega
        simp only [action,hs0,if_false,Bool.false_eq_true]
        exact ⟨hdest,by decide,h1,h2,h3,h4,ha,hm,hz,hm,hout,hn⟩
      · let r:=P.action (s-1) (symbol o z) w v
        obtain ⟨hd,hi,h1,h2,h3,h4,h5⟩:=P.legal _ _ _ _ hh (symbol_bound _ _ ho) hw hv
        have hm:vMove (symbol o z) r.inputMove<3:=by
          unfold vMove
          split
          · decide
          · exact hi
        have hn:(if r.out=0 then 1 else 2)<3:=by split <;> decide
        have hout:(if r.out=0 then a else r.out)<3:=by split <;> assumption
        have hdest:1+r.dest≤P.q+1+1:=by dsimp [r];omega
        simp only [action,hs0,if_false,if_true]
        exact ⟨hdest,by decide,h1,h2,h3,h4,hout,hn,hz,hm,ho,hm⟩


def physicalCfg (M:Bool) (L ext s h k l p:Nat) (A B:List Nat) (F Y:Word):Config :=
  if M then cfg s ext k l p h h A B (inputTape L Y) (originTape L) (inputTape L F)
  else cfg s ext k l h h p A B (inputTape L F) (originTape L) (inputTape L Y)

def lift (M:Bool) (L:Nat) (F:Word) (ext:Nat) (c:Config):Config :=
  physicalCfg M L ext (c.state+1) c.inputHead (c.workHeads.getD 0 0) (c.workHeads.getD 1 0)
    (c.output.length+1) (c.workCells.getD 0 []) (c.workCells.getD 1 []) F c.output

theorem lift_cfg (M:Bool) (L:Nat) (F:Word) (ext s h k l:Nat) (A B:List Nat) (out:Word):
    lift M L F ext (PCMSearchTwin.cfg L s h k l A B out)=
      physicalCfg M L ext (s+1) h k l (out.length+1) A B F out := rfl

def startCfg (M:Bool) (L ext:Nat) (F:Word):Config :=
  physicalCfg M L ext 0 0 0 0 0 (zeroTape L) (zeroTape L) F []

theorem start_step (P:Search) (M:Bool) (F G:Word) (L ext:Nat) (he:ext≤G.length+1):
    step .decision (some (code (spec P M))) G (startCfg M L ext F)=
      lift M L F ext (initial .search (some (PCMSearchTwin.code P)) L) := by
  rw [PCMSearchTwin.initial_cfg,lift_cfg]
  have hL:(inputTape L F).getD 0 0=0:=rfl
  have hE:(inputTape L []).getD 0 0=0:=rfl
  cases M <;> unfold startCfg physicalCfg <;> simp only [if_true,if_false,Bool.false_eq_true] <;>
    rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by change 0<P.q+1;omega)
      (read_good _ _ (PCMClockSplice.zero_good _)) (read_good _ _ (PCMClockSplice.zero_good _))
      (read_good _ _ (input_good _ _)) (read_good _ _ (origin_good _)) (read_good _ _ (input_good _ _))] <;>
    simp [spec,action,moveInput,moveHead,Nat.min_eq_right he,PCMRight.set_same,zeroTape]

theorem shifted_step (P:Search) (M:Bool) (F G:Word) (L ext s h k l:Nat) (A B:List Nat) (out:Word)
    (hs:s<P.q) (he:ext≤G.length+1) (hh:h≤F.length+1) (hL:F.length+1≤L)
    (hw:A.getD k 0<3) (hv:B.getD l 0<3) (ho:out.length<L):
    step .decision (some (code (spec P M))) G (lift M L F ext (PCMSearchTwin.cfg L s h k l A B out))=
      lift M L F ext (step .search (some (PCMSearchTwin.code P)) F (PCMSearchTwin.cfg L s h k l A B out)) := by
  let r:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
  obtain ⟨hd,hi,h1,h2,h3,h4,h5⟩:=P.legal s _ _ _ hs (inputSymbol_bound _ _) hw hv
  have ha:(inputTape L F).getD h 0<3:=read_good _ _ (input_good _ _)
  have hz:(originTape L).getD h 0<3:=read_good _ _ (origin_good _)
  have hb:(inputTape L out).getD (out.length+1) 0<3:=read_good _ _ (input_good _ _)
  have hmove:=move_exact F h r.inputMove hh hi
  have hOut:r.out=0∨r.out=1∨r.out=2:=by have :r.out<3:=h5;omega
  rw [lift_cfg,PCMSearchTwin.step_live _ _ _ _ _ _ _ _ _ _ hs hw hv,lift_cfg]
  cases M
  · simp only [physicalCfg,Bool.false_eq_true,if_false]
    rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by change s+1<P.q+1;omega) hw hv ha hz hb]
    simp only [spec,action,show ¬s+1=0 by omega,if_false,Bool.false_eq_true,show s+1-1=s by omega,symbol_exact]
    rw [PCMRight.set_same,PCMRight.set_same]
    change cfg (1+r.dest) (moveInput G.length ext 1) (moveHead k r.workMove) (moveHead l r.workMove2)
      (moveHead h (vMove (inputSymbol F h) r.inputMove)) (moveHead h (vMove (inputSymbol F h) r.inputMove))
      (moveHead (out.length+1) (if r.out=0 then 1 else 2))
      (A.set k r.write) (B.set l r.write2) (inputTape L F) (originTape L)
      ((inputTape L out).set (out.length+1) (if r.out=0 then (inputTape L out).getD (out.length+1) 0 else r.out))=
      cfg (r.dest+1) ext (moveHead k r.workMove) (moveHead l r.workMove2)
      (moveInput F.length h r.inputMove) (moveInput F.length h r.inputMove)
      ((out++appendAction .search r.out).length+1) (A.set k r.write) (B.set l r.write2)
      (inputTape L F) (originTape L) (inputTape L (out++appendAction .search r.out))
    rw [hmove]
    rcases hOut with ho0|ho1|ho2
    · simp [ho0,moveInput,moveHead,he,appendAction,PCMRight.set_same,Nat.add_comm]
    · have ha:(inputTape L out).set (out.length+1) 1=inputTape L (out++[false]):=input_append L out false ho
      simp [ho1,moveInput,moveHead,he,appendAction,ha,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
    · have ha:(inputTape L out).set (out.length+1) 2=inputTape L (out++[true]):=input_append L out true ho
      simp [ho2,moveInput,moveHead,he,appendAction,ha,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
  · simp only [physicalCfg,if_true]
    rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by change s+1<P.q+1;omega) hw hv hb hz ha]
    simp only [spec,action,show ¬s+1=0 by omega,if_false,show s+1-1=s by omega,if_true,symbol_exact]
    rw [PCMRight.set_same,PCMRight.set_same]
    change cfg (1+r.dest) (moveInput G.length ext 1) (moveHead k r.workMove) (moveHead l r.workMove2)
      (moveHead (out.length+1) (if r.out=0 then 1 else 2))
      (moveHead h (vMove (inputSymbol F h) r.inputMove)) (moveHead h (vMove (inputSymbol F h) r.inputMove))
      (A.set k r.write) (B.set l r.write2)
      ((inputTape L out).set (out.length+1) (if r.out=0 then (inputTape L out).getD (out.length+1) 0 else r.out))
      (originTape L) (inputTape L F)=
      cfg (r.dest+1) ext (moveHead k r.workMove) (moveHead l r.workMove2)
      ((out++appendAction .search r.out).length+1) (moveInput F.length h r.inputMove) (moveInput F.length h r.inputMove)
      (A.set k r.write) (B.set l r.write2) (inputTape L (out++appendAction .search r.out))
      (originTape L) (inputTape L F)
    rw [hmove]
    rcases hOut with ho0|ho1|ho2
    · simp [ho0,moveInput,moveHead,he,appendAction,PCMRight.set_same,Nat.add_comm]
    · have ha:(inputTape L out).set (out.length+1) 1=inputTape L (out++[false]):=input_append L out false ho
      simp [ho1,moveInput,moveHead,he,appendAction,ha,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
    · have ha:(inputTape L out).set (out.length+1) 2=inputTape L (out++[true]):=input_append L out true ho
      simp [ho2,moveInput,moveHead,he,appendAction,ha,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

end ATG.PaperII.SourceRecursionShift

#print axioms ATG.PaperII.SourceRecursionShift.lift_cfg
#print axioms ATG.PaperII.SourceRecursionShift.start_step
#print axioms ATG.PaperII.SourceRecursionShift.shifted_step
