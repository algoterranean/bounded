import PaperIIPCMBooleanClosure

/-! Actual generated-input simulation kernel. A native search source
on an internally supplied raw word can be simulated by a full five-work
decision machine without reading that word from the external input
head. Two work tapes are read-only data and boundary tracks, with
synchronized heads; two simulate source native work tapes; the fifth
buffers real append actions. This is the exact local step needed for
arbitrary word/Boolean composition. The generated-track construction,
reset, and full physical composition remain separate. -/
namespace ATG.PaperII.PCMVirtualInput
open PaperI.Native PCMDecisionFull
open PCMClockSplice (Good zeroTape read_good)
open PCMSearchBuffer (buffer digit)

def data (T : Nat) (F : Word) : List Nat := 0::buffer (T-1) F
def boundary (T : Nat) (F : Word) : List Nat :=
  1::(List.replicate F.length 0++[2]++List.replicate (T-1-F.length) 0)

def symbol (u v : Nat) : Nat :=
  if v=1 then 0 else if v=2 then 3 else u

def motion (v a : Nat) : Nat :=
  if v=2 ∧ a=2 then 1 else a

theorem data_good (T : Nat) (F : Word) : Good (data T F) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hm
  · decide
  · exact PCMSearchBuffer.buffer_good _ _ _ hm

theorem boundary_good (T : Nat) (F : Word) : Good (boundary T F) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hm
  · decide
  · rcases List.mem_append.mp hm with hm|hm
    · rcases List.mem_append.mp hm with hm|hm
      · have hh:=List.eq_of_mem_replicate hm
        omega
      · simp at hm
        omega
    · have hh:=List.eq_of_mem_replicate hm
      omega

theorem data_length (T : Nat) (F : Word) (hT:F.length+1≤T) :
    (data T F).length=T+1 := by
  unfold data
  rw [List.length_cons,PCMSearchBuffer.buffer_length _ _ (by omega)]
  omega

theorem boundary_length (T : Nat) (F : Word) (hT:F.length+1≤T) :
    (boundary T F).length=T+1 := by simp [boundary];omega

theorem data_read (T : Nat) (F : Word) (h : Nat) (hp:0<h) (hh:h≤F.length) :
    (data T F).getD h 0=digit (F.getD (h-1) false) := by
  have h1:h=(h-1)+1:=by omega
  rw [h1]
  simp only [data,List.getD_cons_succ,Nat.add_sub_cancel]
  exact PCMSearchBuffer.buffer_data _ _ _ (by omega)

theorem boundary_read (T : Nat) (F : Word) (h : Nat) (hh:h≤F.length+1) :
    (boundary T F).getD h 0=if h=0 then 1 else if h≤F.length then 0 else 2 := by
  cases h with
  | zero=>rfl
  | succ n =>
    simp only [boundary,List.getD_cons_succ,Nat.succ_ne_zero,if_false]
    rw [List.append_assoc]
    by_cases hn:n<F.length
    · rw [if_pos (by omega)]
      rw [List.getD_append _ _ _ _ (by simp;omega)]
      have hlt:n<(List.replicate F.length 0).length:=by simp;exact hn
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlt]
    · have he:n=F.length:=by omega
      subst n
      rw [if_neg (by omega)]
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self]
      simp

theorem symbol_bound (u v : Nat) (hu:u<3) : symbol u v<4 := by
  by_cases h1:v=1
  · simp [symbol,h1]
  · by_cases h2:v=2
    · simp [symbol,h2]
    · simp [symbol,h1,h2];omega

theorem input_symbol (T : Nat) (F : Word) (h : Nat) (hh:h≤F.length+1) :
    symbol ((data T F).getD h 0) ((boundary T F).getD h 0)=inputSymbol F h := by
  rw [boundary_read _ _ _ hh]
  by_cases hz:h=0
  · simp [hz,symbol,inputSymbol]
  · by_cases hm:h≤F.length
    · rw [data_read _ _ _ (by omega) hm]
      simp [symbol,inputSymbol,hz,hm,digit]
      cases F[h-1]?.getD false <;> rfl
    · simp [symbol,inputSymbol,hz,hm]

theorem move_correct (T : Nat) (F : Word) (h a : Nat) (hh:h≤F.length+1) (ha:a<3) :
    moveHead h (motion ((boundary T F).getD h 0) a)=moveInput F.length h a := by
  rw [boundary_read _ _ _ hh]
  by_cases hz:h=0
  · subst h
    have hle:moveHead 0 a≤F.length+1:=by unfold moveHead;omega
    simp [motion,moveInput,Nat.min_eq_right hle]
  · by_cases hm:h≤F.length
    · have hle:moveHead h a≤F.length+1:=by unfold moveHead;omega
      simp [motion,moveInput,hz,hm,Nat.min_eq_right hle]
    · have he:h=F.length+1:=by omega
      by_cases ha2:a=2
      · simp [motion,moveInput,he,ha2,moveHead]
      · have hle:moveHead h a≤F.length+1:=by unfold moveHead;omega
        simp [motion,moveInput,hz,hm,ha2,Nat.min_eq_right hle]

def action (P : PCMSearchTwin.Spec) (s _a w v x y z : Nat) : Action :=
  let r:=P.action s (symbol w v) x y
  let m:=motion v r.inputMove
  ⟨r.dest,1,w,m,v,m,r.write,r.workMove,r.write2,r.workMove2,
    (if r.out=0 then z else r.out),(if r.out=0 then 1 else 2)⟩

def spec (P : PCMSearchTwin.Spec) : PCMDecisionFull.Spec where
  q:=P.q
  action:=action P
  pos:=P.pos
  legal:=by
    intro s a w v x y z hs ha hw hv hx hy hz
    obtain ⟨hd,hi,h1,h2,h3,h4,ho⟩:=P.legal s _ _ _ hs (symbol_bound _ _ hw) hx hy
    have hm:motion v (P.action s (symbol w v) x y).inputMove<3:=by unfold motion;split <;> omega
    simp [action,hd,h1,h2,h3,h4,hw,hv,hm]
    split <;> simp [ho,hz]

def lift (T : Nat) (F : Word) (realHead : Nat) (c : Config) : Config :=
  cfg c.state realHead c.inputHead c.inputHead (c.workHeads.getD 0 0) (c.workHeads.getD 1 0) c.output.length
    (data T F) (boundary T F) (c.workCells.getD 0 []) (c.workCells.getD 1 []) (buffer T c.output)

theorem lift_cfg (T : Nat) (F : Word) (realHead s h k l : Nat) (A B : List Nat) (out : Word) :
    lift T F realHead (PCMSearchTwin.cfg T s h k l A B out)=
      cfg s realHead h h k l out.length (data T F) (boundary T F) A B (buffer T out) := rfl

theorem step_virtual (P : PCMSearchTwin.Spec) (F external : Word) (T realHead s h k l : Nat)
    (A B : List Nat) (out : Word) (hs:s<P.q) (hh:h≤F.length+1) (hReal:realHead≤external.length+1)
    (hw:A.getD k 0<3) (hv:B.getD l 0<3) (ho:out.length≤T) :
    step .decision (some (code (spec P))) external (lift T F realHead (PCMSearchTwin.cfg T s h k l A B out))=
      lift T F realHead (step .search (some (PCMSearchTwin.code P)) F (PCMSearchTwin.cfg T s h k l A B out)) := by
  let r:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
  obtain ⟨hd,hi,h1,h2,h3,h4,hO⟩:=P.legal s (inputSymbol F h) (A.getD k 0) (B.getD l 0) hs (inputSymbol_bound _ _) hw hv
  rw [lift_cfg,step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ (data_good _ _))
    (read_good _ _ (boundary_good _ _)) hw hv (read_good _ _ (PCMSearchBuffer.buffer_good _ _)),
    PCMSearchTwin.step_live _ _ _ _ _ _ _ _ _ _ hs hw hv,lift_cfg]
  simp only [spec,action,input_symbol _ _ _ hh,move_correct _ _ _ _ hh hi]
  have hstay:moveInput external.length realHead 1=realHead:=by simp [moveInput,moveHead,hReal]
  rw [hstay,PCMRight.set_same,PCMRight.set_same]
  change cfg r.dest realHead (moveInput F.length h r.inputMove) (moveInput F.length h r.inputMove)
    (moveHead k r.workMove) (moveHead l r.workMove2) (moveHead out.length (if r.out=0 then 1 else 2))
    (data T F) (boundary T F) (A.set k r.write) (B.set l r.write2)
    ((buffer T out).set out.length (if r.out=0 then (buffer T out).getD out.length 0 else r.out))=
    cfg r.dest realHead (moveInput F.length h r.inputMove) (moveInput F.length h r.inputMove)
    (moveHead k r.workMove) (moveHead l r.workMove2) (out++appendAction .search r.out).length
    (data T F) (boundary T F) (A.set k r.write) (B.set l r.write2) (buffer T (out++appendAction .search r.out))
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
#print axioms input_symbol
#print axioms move_correct
#print axioms step_virtual
end ATG.PaperII.PCMVirtualInput
