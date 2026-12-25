import PaperIIPCMFiniteClock

/-! Actual one-work decision to two-bit marked search compiler.
The decision program is simulated on the original input and the same
physical work tape; no hidden verdict bit or output stream. The two
terminal-only output microsteps append the Boolean and physical true
marker. Source-clock correctness requires a genuine certified terminal
run by the original clock; the finite-clock compiler supplies this
including actual timeout defaults for its restricted source family. -/
namespace ATG.PaperII.PCMBoolWord
open PaperI.Native PCMEnum PCMClocked PCMKernelClosure
open PCMCutoff (iter iter_add)
-- aliases kept separate: search and decision tables have different fields.

def action (P : PCMDecisionCounter.Spec) (s a w : Nat) : PCMCounter.Action :=
  if s<P.q then
    let r := P.action s a w
    ⟨r.dest,r.inputMove,r.write,r.workMove,0⟩
  else if s=P.q then ⟨P.q+2,1,w,1,2⟩
  else if s=P.q+1 then ⟨P.q+2,1,w,1,1⟩
  else ⟨P.q+3,1,w,1,2⟩

def spec (P : PCMDecisionCounter.Spec) : PCMCounter.Spec where
  q := P.q+3
  action := action P
  pos := by omega
  legal := by
    intro s a w hs ha hw
    unfold action
    split
    · rename_i h
      obtain ⟨hd,hi,hwr,hm⟩ := P.legal s a w h ha hw
      simp [hi,hwr,hm]; omega
    · split
      · simp [hw]
      · split <;> simp [hw]

def drun (P : PCMDecisionCounter.Spec) (F : Word) (T t : Nat) : Config :=
  iter (step .decision (some (PCMDecisionCounter.code P)) F)
    (PCMDecisionCounter.cfg T 0 0 0 (List.replicate (T+1) 0)) t

def srun (P : PCMDecisionCounter.Spec) (F : Word) (T t : Nat) : Config :=
  iter (step .search (some (PCMCounter.code (spec P))) F)
    (PCMCounter.cfg T 0 0 0 (List.replicate (T+1) 0) []) t

theorem cfg_data (P : PCMDecisionCounter.Spec) (F : Word) (T t : Nat) :
    ∃ s h k tape, drun P F T t = PCMDecisionCounter.cfg T s h k tape ∧
      s≤P.q+1 ∧ h≤F.length+1 ∧ (∀ w∈tape,w<3) := by
  induction t with
  | zero =>
    refine ⟨0,0,0,List.replicate (T+1) 0,rfl,by omega,by omega,?_⟩
    intro w hw
    simp at hw
    omega
  | succ t ih =>
    obtain ⟨s,h,k,tape,he,hs,hh,hw⟩ := ih
    have hread : tape.getD k 0<3 := by
      by_cases hk:k<tape.length
      · exact hw _ (PaperI.Native.getD_mem hk)
      · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none_iff.mpr (by omega : tape.length≤k)]
    by_cases hl:s<P.q
    · let r := P.action s (inputSymbol F h) (tape.getD k 0)
      obtain ⟨hd,hi,hwr,hm⟩ := P.legal s (inputSymbol F h) (tape.getD k 0) hl (inputSymbol_bound _ _) hread
      refine ⟨r.dest,moveInput F.length h r.inputMove,moveHead k r.workMove,
        tape.set k r.write,?_,hd,moveInput_bound _ _ _,?_⟩
      · simp only [drun,iter]
        rw [show iter (step .decision (some (PCMDecisionCounter.code P)) F)
          (PCMDecisionCounter.cfg T 0 0 0 (List.replicate (T+1) 0)) t =
          PCMDecisionCounter.cfg T s h k tape from he,PCMDecisionCounter.step_live _ _ _ _ _ _ _ hl hread]
      · intro w hw'
        rcases List.mem_or_eq_of_mem_set hw' with hw'|hw'
        · exact hw _ hw'
        · rw [hw']; exact hwr
    · refine ⟨s,h,k,tape,?_,hs,hh,hw⟩
      simp only [drun,iter]
      rw [show iter (step .decision (some (PCMDecisionCounter.code P)) F)
          (PCMDecisionCounter.cfg T 0 0 0 (List.replicate (T+1) 0)) t =
          PCMDecisionCounter.cfg T s h k tape from he]
      exact terminal_frozen (show (PCMDecisionCounter.code P).q≤(PCMDecisionCounter.cfg T s h k tape).state from by
        change P.q≤s; omega)

def lift (T : Nat) (c : Config) : Config :=
  PCMCounter.cfg T c.state c.inputHead (c.workHeads.getD 0 0) (c.workCells.getD 0 []) []

theorem lift_cfg (T s h k : Nat) (tape : List Nat) :
    lift T (PCMDecisionCounter.cfg T s h k tape)=PCMCounter.cfg T s h k tape [] := rfl

theorem lift_step (P : PCMDecisionCounter.Spec) (F : Word) (T s h k : Nat) (tape : List Nat)
    (hs:s<P.q) (hw:tape.getD k 0<3) :
    step .search (some (PCMCounter.code (spec P))) F (lift T (PCMDecisionCounter.cfg T s h k tape))=
      lift T (step .decision (some (PCMDecisionCounter.code P)) F (PCMDecisionCounter.cfg T s h k tape)) := by
  rw [lift_cfg,PCMCounter.step_live _ _ _ _ _ _ _ _ (by simp [spec]; omega) hw,
    PCMDecisionCounter.step_live _ _ _ _ _ _ _ hs hw,lift_cfg]
  simp [spec,action,hs,appendAction]

theorem mirror (P : PCMDecisionCounter.Spec) (F : Word) (T t : Nat)
    (h : ∀ j<t, (drun P F T j).state<P.q) :
    srun P F T t = lift T (drun P F T t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hi := ih (fun j hj=>h j (by omega))
    obtain ⟨s,k,l,tape,he,hs,hk,hw⟩ := cfg_data P F T t
    have hl := h t (by omega)
    rw [he] at hl
    change s<P.q at hl
    have hread : tape.getD l 0<3 := by
      by_cases hh:l<tape.length
      · exact hw _ (PaperI.Native.getD_mem hh)
      · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none_iff.mpr (by omega : tape.length≤l)]
    change step .search (some (PCMCounter.code (spec P))) F (srun P F T t) =
      lift T (step .decision (some (PCMDecisionCounter.code P)) F (drun P F T t))
    rw [hi,he]
    exact lift_step _ _ _ _ _ _ _ hl hread

theorem emit (P : PCMDecisionCounter.Spec) (F : Word) (T s h k : Nat) (tape : List Nat)
    (hs:P.q≤s) (hs':s≤P.q+1) (hh:h≤F.length+1) (hw:tape.getD k 0<3) :
    iter (step .search (some (PCMCounter.code (spec P))) F)
      (PCMCounter.cfg T s h k tape []) 2 =
      PCMCounter.cfg T (spec P).q h k tape (mark [s==P.q]) := by
  let b:=s==P.q
  have ha : step .search (some (PCMCounter.code (spec P))) F (PCMCounter.cfg T s h k tape []) =
      PCMCounter.cfg T (P.q+2) h k tape [b] := by
    rw [PCMCounter.step_live _ _ _ _ _ _ _ _ (by simp [spec];omega) hw]
    have he : s=P.q ∨ s=P.q+1 := by omega
    rcases he with rfl|rfl
    · simp [spec,action,b,appendAction,moveInput,moveHead,Nat.min_eq_right hh]
    · simp [spec,action,b,appendAction,moveInput,moveHead,Nat.min_eq_right hh,
        show ¬P.q+1<P.q by omega,show (P.q+1==P.q)=false from by simp [beq_eq_false_iff_ne]]
  have hb : step .search (some (PCMCounter.code (spec P))) F (PCMCounter.cfg T (P.q+2) h k tape [b]) =
      PCMCounter.cfg T (spec P).q h k tape (mark [b]) := by
    rw [PCMCounter.step_live _ _ _ _ _ _ _ _ (by simp [spec]) hw]
    simp [spec,action,appendAction,moveInput,moveHead,Nat.min_eq_right hh,mark]
  change step .search (some (PCMCounter.code (spec P))) F
    (step .search (some (PCMCounter.code (spec P))) F (PCMCounter.cfg T s h k tape [])) = _
  rw [ha,hb]

theorem frozen_drun (P : PCMDecisionCounter.Spec) (F : Word) (T t l : Nat)
    (h:P.q≤(drun P F T t).state) : drun P F T (t+l)=drun P F T t := by
  unfold drun
  rw [iter_add]
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [iter,ih]
    exact terminal_frozen h

theorem compiled_run (P : PCMDecisionCounter.Spec) (F : Word) (T t : Nat)
    (h:P.q≤(drun P F T t).state) :
    ∃ u h k tape, u≤t+2 ∧
      srun P F T u =
        PCMCounter.cfg T (spec P).q h k tape (mark [(drun P F T t).state==P.q]) := by
  let E := fun j => P.q≤(drun P F T j).state
  have hE : ∃ j, E j := ⟨t,h⟩
  let j := Nat.find hE
  have hj : j≤t := Nat.find_min' hE h
  have hjE : E j := Nat.find_spec hE
  have pre : ∀ i<j,(drun P F T i).state<P.q := by
    intro i hi
    have hn := Nat.find_min hE hi
    dsimp [E] at hn
    omega
  obtain ⟨s,h,k,tape,he,hs,hh,hw⟩ := cfg_data P F T j
  have hsource : P.q≤s := by simpa [E,he,PCMDecisionCounter.cfg] using hjE
  have hsame : drun P F T t = drun P F T j := by
    rw [show t=j+(t-j) by omega,frozen_drun P F T j (t-j) hjE]
  have hm:=mirror P F T j pre
  rw [he,lift_cfg] at hm
  have hread : tape.getD k 0<3 := by
    by_cases hn:k<tape.length
    · exact hw _ (PaperI.Native.getD_mem hn)
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none_iff.mpr (by omega : tape.length≤k)]
  have hem:=emit P F T s h k tape hsource hs hh hread
  refine ⟨j+2,h,k,tape,by omega,?_⟩
  unfold srun
  rw [iter_add,show iter (step .search (some (PCMCounter.code (spec P))) F)
      (PCMCounter.cfg T 0 0 0 (List.replicate (T+1) 0) []) j=PCMCounter.cfg T s h k tape [] from hm,
    hem,hsame,he]
  rfl

theorem source_state (P : PCMDecisionCounter.Spec) (F : Word) (d : Nat) :
    let t := (F.length+2)^(d+1)
    decisionValue (PCMDecisionCounter.routine P d) (mark F) =
      ((drun P F t t).state==P.q) := by
  intro t
  have hp := ATG.PaperII.Loader.serialize_exact .decision (PCMDecisionCounter.code P)
    (PCMDecisionCounter.code_legal P)
  unfold decisionValue actualLast
  simp only [PCMDecisionCounter.routine,Routine.degree,List.length_replicate,hp,unmark_mark,
    Bind.bind,Option.bind,PCMDecisionCounter.initial_cfg]
  unfold drun
  rw [PCMCutoff.iter_chain]
  rfl

theorem prefix_state (P : PCMDecisionCounter.Spec) (F : Word) (t T : Nat) (ht:t≤T) :
    (drun P F t t).state=(drun P F T t).state := by
  let C:=PCMDecisionCounter.code P
  let M:=some C
  let f:=step .decision M F
  let X:=makeChain f (initial .decision M t) t
  let Y:=makeChain f (initial .decision M T) T
  have hp := ATG.PaperII.Loader.serialize_exact .decision C (PCMDecisionCounter.code_legal P)
  have hx : checkRows .decision M F t X=true :=
    (checkRows_exact _ _ _ _ _).mpr ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
  have hy : checkRows .decision M F T Y=true :=
    (checkRows_exact _ _ _ _ _).mpr ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
  have he := checked_trace_common_prefix hp ht hy hx
  have hlast := congrArg (fun Z : List Config => (Z.getD t (initial .decision M t)).state) he
  have hidx : t<Y.length := by simp [Y,makeChain_length]; omega
  have hproject : ((projectRows t Y).getD t (initial .decision M t)).state =
      (Y.getD t (initial .decision M T)).state := by
    unfold projectRows
    simp [List.getD_eq_getElem?_getD,List.getElem?_map,
      show t<t+1 by omega,List.getElem?_eq_getElem hidx,restrictConfig]
  change (X.getD t (initial .decision M t)).state=((projectRows t Y).getD t (initial .decision M t)).state at hlast
  rw [hproject] at hlast
  unfold Y at hlast
  rw [ATG.PaperII.Loader.makeChain_getD_at _ _ _ T t ht] at hlast
  unfold drun
  rw [PCMCutoff.iter_chain,PCMCutoff.iter_chain]
  simpa [X,Y,f,M,C,PCMDecisionCounter.initial_cfg] using hlast

/-- Every genuinely clock-terminal one-work decision source has a
native marked Boolean-output version. This covers arbitrary fixed d,
but not timed-out arbitrary sources unless separately wrapped. -/
theorem boolWord_rep (P : PCMDecisionCounter.Spec) (d : Nat)
    (terminates : ∀ F : Word, let t := (F.length+2)^(d+1)
      P.q≤(drun P F t t).state) :
    WRep (fun F => asBit (decisionValue (PCMDecisionCounter.routine P d) (mark F))) := by
  refine ⟨PCMCounter.routine (spec P) (d+1),fun F => ?_⟩
  let t := (F.length+2)^(d+1)
  let T := (F.length+2)^((d+1)+1)
  have ht2 : 2≤t := by
    calc
      2≤F.length+2 := by omega
      _≤t := by dsimp [t]; rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hbig : 2*t≤T := by
    dsimp [T,t]
    rw [Nat.pow_succ,Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have htT : t≤T := by omega
  have hstate := prefix_state P F t T htT
  have hterm : P.q≤(drun P F T t).state := by rw [←hstate]; exact terminates F
  obtain ⟨u,h,k,tape,hu,hr⟩ := compiled_run P F T t hterm
  change searchValue (PCMCounter.routine (spec P) (d+1)) (mark F)=mark [decisionValue (PCMDecisionCounter.routine P d) (mark F)]
  rw [source_state,hstate]
  exact PCMCounter.routine_correct (spec P) (d+1) F _ u h k tape (by dsimp [T] at *; omega) hr

theorem finite_clock_boolWord (S : PCMFiniteClock.Source) :
    WRep (fun F => asBit (decisionValue (PCMDecisionCounter.routine (PCMFiniteClock.sourceSpec S) 0) (mark F))) := by
  have h := boolWord_rep (PCMFiniteClock.wrapper S) 2 (by
    intro F
    let T := (F.length+2)^3
    have hb : 4*(F.length+2)≤T := by
      calc
        _ ≤ (F.length+2)^2*(F.length+2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2≤F.length+2 by omega) 2)
        _ = T := rfl
    have hT : F.length+2≤T := by omega
    have htime : 3*F.length+7≤T := by omega
    have hr := PCMFiniteClock.wrapperRun S F T hT
    have ht : (PCMFiniteClock.wrapper S).q≤(drun (PCMFiniteClock.wrapper S) F T (3*F.length+7)).state := by
      unfold drun
      rw [hr]
      split <;> simp [PCMDecisionCounter.cfg]
    change (PCMFiniteClock.wrapper S).q≤(drun (PCMFiniteClock.wrapper S) F T T).state
    have he := congrArg (fun u => drun (PCMFiniteClock.wrapper S) F T u) (show T=(3*F.length+7)+(T-(3*F.length+7)) by omega)
    change drun (PCMFiniteClock.wrapper S) F T T=drun (PCMFiniteClock.wrapper S) F T ((3*F.length+7)+(T-(3*F.length+7))) at he
    rw [he,frozen_drun _ _ _ _ _ ht]
    exact ht)
  obtain ⟨r,hr⟩ := h
  exact ⟨r,fun F => by rw [hr]; change mark [decisionValue (PCMDecisionCounter.routine (PCMFiniteClock.wrapper S) 2) (mark F)] = mark [decisionValue (PCMDecisionCounter.routine (PCMFiniteClock.sourceSpec S) 0) (mark F)]; rw [PCMFiniteClock.clock_preserving]⟩

#print axioms cfg_data
#print axioms mirror
#print axioms emit
#print axioms compiled_run
#print axioms prefix_state
#print axioms boolWord_rep
#print axioms finite_clock_boolWord
end ATG.PaperII.PCMBoolWord
