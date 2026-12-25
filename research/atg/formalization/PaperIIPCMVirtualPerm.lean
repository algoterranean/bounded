import PaperIIPCMFromPacked
import PaperIIPCMGeneratedTracks

/-! The exact generated-input source simulation in composition sector
order: source work0/work1, generated data/boundary, buffered output.
The permutation is compiled into actual row fields, not a physical
data exchange or hidden movement. -/
namespace ATG.PaperII.PCMVirtualPerm
open PaperI.Native PCMDecisionFull
open PCMClockSplice (Good zeroTape read_good)
open PCMSearchBuffer (buffer digit)
open PCMVirtualInput (data boundary symbol motion symbol_bound input_symbol move_correct)
def action (P : PCMSearchTwin.Spec) (s _a w v x y z : Nat) : Action :=
  let r:=P.action s (symbol x y) w v
  let m:=motion y r.inputMove
  ⟨r.dest,1,r.write,r.workMove,r.write2,r.workMove2,x,m,y,m,
    (if r.out=0 then z else r.out),(if r.out=0 then 1 else 2)⟩

def spec (P : PCMSearchTwin.Spec) : PCMDecisionFull.Spec where
  q:=P.q
  action:=action P
  pos:=P.pos
  legal:=by
    intro s a w v x y z hs ha hw hv hx hy hz
    obtain ⟨hd,hi,h1,h2,h3,h4,ho⟩:=P.legal s _ _ _ hs (symbol_bound _ _ hx) hw hv
    have hm:motion y (P.action s (symbol x y) w v).inputMove<3:=by unfold motion;split <;> omega
    simp [action,hd,h1,h2,h3,h4,hx,hy,hm]
    split <;> simp [ho,hz]

def lift (T : Nat) (F : Word) (realHead : Nat) (c : Config) : Config :=
  cfg c.state realHead (c.workHeads.getD 0 0) (c.workHeads.getD 1 0) c.inputHead c.inputHead c.output.length
    (c.workCells.getD 0 []) (c.workCells.getD 1 []) (data T F) (boundary T F) (buffer T c.output)

theorem lift_cfg (T : Nat) (F : Word) (realHead s h k l : Nat) (A B : List Nat) (out : Word) :
    lift T F realHead (PCMSearchTwin.cfg T s h k l A B out)=
      cfg s realHead k l h h out.length A B (data T F) (boundary T F) (buffer T out) := rfl

theorem step_virtual (P : PCMSearchTwin.Spec) (F external : Word) (T realHead s h k l : Nat)
    (A B : List Nat) (out : Word) (hs:s<P.q) (hh:h≤F.length+1) (hReal:realHead≤external.length+1)
    (hw:A.getD k 0<3) (hv:B.getD l 0<3) (ho:out.length≤T) :
    step .decision (some (code (spec P))) external (lift T F realHead (PCMSearchTwin.cfg T s h k l A B out))=
      lift T F realHead (step .search (some (PCMSearchTwin.code P)) F (PCMSearchTwin.cfg T s h k l A B out)) := by
  let r:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
  obtain ⟨hd,hi,h1,h2,h3,h4,hO⟩:=P.legal s (inputSymbol F h) (A.getD k 0) (B.getD l 0) hs (inputSymbol_bound _ _) hw hv
  rw [lift_cfg,step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hw hv (read_good _ _ (PCMVirtualInput.data_good _ _))
    (read_good _ _ (PCMVirtualInput.boundary_good _ _)) (read_good _ _ (PCMSearchBuffer.buffer_good _ _)),
    PCMSearchTwin.step_live _ _ _ _ _ _ _ _ _ _ hs hw hv,lift_cfg]
  simp only [spec,action,input_symbol _ _ _ hh,move_correct _ _ _ _ hh hi]
  have hstay:moveInput external.length realHead 1=realHead:=by simp [moveInput,moveHead,hReal]
  rw [hstay,PCMRight.set_same,PCMRight.set_same]
  change cfg r.dest realHead (moveHead k r.workMove) (moveHead l r.workMove2)
    (moveInput F.length h r.inputMove) (moveInput F.length h r.inputMove) (moveHead out.length (if r.out=0 then 1 else 2))
    (A.set k r.write) (B.set l r.write2) (data T F) (boundary T F)
    ((buffer T out).set out.length (if r.out=0 then (buffer T out).getD out.length 0 else r.out))=
    cfg r.dest realHead (moveHead k r.workMove) (moveHead l r.workMove2)
    (moveInput F.length h r.inputMove) (moveInput F.length h r.inputMove) (out++appendAction .search r.out).length
    (A.set k r.write) (B.set l r.write2) (data T F) (boundary T F) (buffer T (out++appendAction .search r.out))
  have hR:r.out<3:=hO
  have hc:r.out=0 ∨ r.out=1 ∨ r.out=2:=by omega
  rcases hc with h|h|h
  · simp [h,appendAction,moveHead]
  · have he:(buffer T out).set out.length 1=buffer T (out++[false]):=PCMSearchBuffer.buffer_append T out false ho
    simp [h,appendAction,moveHead,he]
  · have he:(buffer T out).set out.length 2=buffer T (out++[true]):=PCMSearchBuffer.buffer_append T out true ho
    simp [h,appendAction,moveHead,he]

def vrun (P : PCMSearchTwin.Spec) (F external : Word) (T realHead t : Nat) : Config :=
  PCMCutoff.iter (step .decision (some (code (spec P))) external)
    (lift T F realHead (initial .search (some (PCMSearchTwin.code P)) T)) t

/-- Full actual prefix of source execution on the generated physical
input tracks, including true terminal freeze. Both actual source
work tapes and buffered output remain represented at every prefix. -/
theorem virtual_prefix (P : PCMSearchTwin.Spec) (F external : Word) (T realHead t : Nat)
    (hReal:realHead≤external.length+1) (ht:t≤T) :
    ∃ s h k l A B out,PCMSearchBuffer.srun P F T t=PCMSearchTwin.cfg T s h k l A B out ∧
      vrun P F external T realHead t=lift T F realHead (PCMSearchBuffer.srun P F T t) ∧
      h≤F.length+1 ∧ out.length≤t ∧ Good A ∧ Good B := by
  induction t with
  | zero=>
    refine ⟨0,0,0,0,zeroTape T,zeroTape T,[],?_,rfl,by omega,by simp,PCMClockSplice.zero_good _,PCMClockSplice.zero_good _⟩
    unfold PCMSearchBuffer.srun
    rw [PCMCutoff.iter,PCMSearchTwin.initial_cfg]
    rfl
  | succ n ih =>
    obtain ⟨s,h,k,l,A,B,out,he,hr,hh,ho,gA,gB⟩:=ih (by omega)
    by_cases hl:s<P.q
    · let r:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
      obtain ⟨hd,hi,h1,h2,h3,h4,hO⟩:=P.legal s (inputSymbol F h) (A.getD k 0) (B.getD l 0) hl (inputSymbol_bound _ _) (read_good _ _ gA) (read_good _ _ gB)
      refine ⟨r.dest,moveInput F.length h r.inputMove,moveHead k r.workMove,moveHead l r.workMove2,
        A.set k r.write,B.set l r.write2,out++appendAction .search r.out,?_,?_,moveInput_bound _ _ _,?_,
        PCMClockSplice.set_good _ _ _ gA h1,PCMClockSplice.set_good _ _ _ gB h3⟩
      · change step .search (some (PCMSearchTwin.code P)) F (PCMSearchBuffer.srun P F T n)=_
        rw [he,PCMSearchTwin.step_live _ _ _ _ _ _ _ _ _ _ hl (read_good _ _ gA) (read_good _ _ gB)]
      · change step .decision (some (code (spec P))) external (vrun P F external T realHead n)=
          lift T F realHead (step .search (some (PCMSearchTwin.code P)) F (PCMSearchBuffer.srun P F T n))
        rw [hr,he]
        exact step_virtual _ _ _ _ _ _ _ _ _ _ _ _ hl hh hReal (read_good _ _ gA) (read_good _ _ gB) (by omega)
      · rw [List.length_append];have:=PCMSearchBuffer.append_bound r.out;omega
    · have hsF:step .search (some (PCMSearchTwin.code P)) F (PCMSearchBuffer.srun P F T n)=PCMSearchBuffer.srun P F T n:=
        terminal_frozen (by rw [he];change P.q≤s;omega)
      have hdF:step .decision (some (code (spec P))) external (vrun P F external T realHead n)=vrun P F external T realHead n:=
        terminal_frozen (by rw [hr,he,lift_cfg];change P.q≤s;omega)
      refine ⟨s,h,k,l,A,B,out,?_,?_,hh,by omega,gA,gB⟩
      · change step .search (some (PCMSearchTwin.code P)) F (PCMSearchBuffer.srun P F T n)=_
        rw [hsF,he]
      · change step .decision (some (code (spec P))) external (vrun P F external T realHead n)=
          lift T F realHead (step .search (some (PCMSearchTwin.code P)) F (PCMSearchBuffer.srun P F T n))
        rw [hdF,hsF,hr]

#print axioms virtual_prefix
#print axioms step_virtual
end ATG.PaperII.PCMVirtualPerm
