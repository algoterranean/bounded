import PNP.TM.Subroutine

/-! Attach a fixed finite family of subroutines to selected control states.
Each branch has a compile-time slot width; unused states reject. Dispatch
takes one real stay transition and preserves the entire tape. -/
namespace PNP.TM.FiniteDispatch

open Subroutine

def sourceState (n branches width : Nat) (q : Fin n) : Fin (n+width*branches) :=
  ⟨q.val, by omega⟩

def branchState (n : Nat) {branches width : Nat} {sizes : Fin branches → Nat}
    (bound : ∀ i, sizes i ≤ width) (i : Fin branches) (q : Fin (sizes i)) :
    Fin (n+width*branches) :=
  ⟨n+width*i.val+q.val, by
    have hh := Nat.mul_le_mul_left width (show i.val+1 ≤ branches by omega)
    have hq := bound i
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega⟩

variable {n branches width : Nat} {sizes : Fin branches → Nat}

def bodyTransition (n : Nat) (bodies : (i : Fin branches) → TM (sizes i))
    (bound : ∀ i, sizes i ≤ width) (i : Fin branches) (localState : Nat) (s : Symbol) :
    Transition (n+width*branches) :=
  if hq : localState < sizes i then
    let t := (bodies i).transition ⟨localState,hq⟩ s
    ⟨mapState (branchState n bound i) MachineState.halted t.nextState,t.write,t.move⟩
  else ⟨.halted .reject,s,.stay⟩

def machine (source : TM n) (exits : Fin n → Option (Fin branches))
    (bodies : (i : Fin branches) → TM (sizes i))
    (bound : ∀ i, sizes i ≤ width) : TM (n+width*branches) where
  start := sourceState n branches width source.start
  transition := fun q s =>
    if h : q.val < n then
      let p : Fin n := ⟨q.val,h⟩
      match exits p with
      | some i => ⟨.running (branchState n bound i (bodies i).start),s,.stay⟩
      | none => let t := source.transition p s
        ⟨mapState (sourceState n branches width) MachineState.halted t.nextState,t.write,t.move⟩
    else if hw : 0 < width then
      let i : Fin branches := ⟨(q.val-n)/width, by
        apply (Nat.div_lt_iff_lt_mul hw).mpr
        have hh := q.isLt
        rw [Nat.mul_comm branches width]
        omega⟩
      bodyTransition n bodies bound i ((q.val-n)%width) s
    else ⟨.halted .reject,s,.stay⟩

theorem source_transition (source : TM n) (exits : Fin n → Option (Fin branches))
    (bodies : (i : Fin branches) → TM (sizes i)) (bound : ∀ i, sizes i ≤ width)
    (q : Fin n) (s : Symbol) (h : exits q = none) :
    (machine source exits bodies bound).transition (sourceState n branches width q) s =
      ⟨mapState (sourceState n branches width) MachineState.halted (source.transition q s).nextState,
        (source.transition q s).write,(source.transition q s).move⟩ := by
  simp [machine,sourceState,q.isLt,h]

theorem exit_transition (source : TM n) (exits : Fin n → Option (Fin branches))
    (bodies : (i : Fin branches) → TM (sizes i)) (bound : ∀ i, sizes i ≤ width)
    (q : Fin n) (s : Symbol) (i : Fin branches) (h : exits q = some i) :
    (machine source exits bodies bound).transition (sourceState n branches width q) s =
      ⟨.running (branchState n bound i (bodies i).start),s,.stay⟩ := by
  simp [machine,sourceState,q.isLt,h]

theorem branch_transition (source : TM n) (exits : Fin n → Option (Fin branches))
    (bodies : (i : Fin branches) → TM (sizes i)) (bound : ∀ i, sizes i ≤ width)
    (i : Fin branches) (q : Fin (sizes i)) (s : Symbol) :
    (machine source exits bodies bound).transition (branchState n bound i q) s =
      ⟨mapState (branchState n bound i) MachineState.halted ((bodies i).transition q s).nextState,
        ((bodies i).transition q s).write,((bodies i).transition q s).move⟩ := by
  have hq : q.val < width := Nat.lt_of_lt_of_le q.isLt (bound i)
  have hw : 0 < width := by omega
  have hn : ¬n+width*i.val+q.val < n := by omega
  have hd : (n+width*i.val+q.val-n)/width = i.val := by
    rw [show n+width*i.val+q.val-n = q.val+i.val*width by rw [Nat.mul_comm width]; omega,
      Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hq, Nat.zero_add]
  have hm : (n+width*i.val+q.val-n)%width = q.val := by
    rw [show n+width*i.val+q.val-n = q.val+i.val*width by rw [Nat.mul_comm width]; omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  have hi : ∀ h, (⟨(n+width*i.val+q.val-n)/width,h⟩ : Fin branches) = i := by
    intro h; exact Fin.ext hd
  simp only [machine,branchState]
  rw [dif_neg hn,dif_pos hw]
  rw [hi,hm]
  simp only [bodyTransition,q.isLt,dif_pos,Fin.eta]

theorem prefix_run (source : TM n) (exits : Fin n → Option (Fin branches))
    (bodies : (i : Fin branches) → TM (sizes i)) (bound : ∀ i, sizes i ≤ width)
    (safe : ∀ q s next, (source.transition q s).nextState = .running next → exits q = none)
    (input output : Tape) (k : Nat) (q : Fin n)
    (h : steps source ⟨.running source.start,input⟩ k = ⟨.running q,output⟩) :
    steps (machine source exits bodies bound)
      ⟨.running (machine source exits bodies bound).start,input⟩ k =
      ⟨.running (sourceState n branches width q),output⟩ := by
  have hr := Subroutine.steps_running source (machine source exits bodies bound)
    (sourceState n branches width) (by
      intro p s next hp
      rw [source_transition source exits bodies bound p s (safe p s next hp),hp]
      rfl) ⟨.running source.start,input⟩ k q (by rw [h])
  simpa only [h,mapConfig,mapState,machine] using hr

theorem exit_run (source : TM n) (exits : Fin n → Option (Fin branches))
    (bodies : (i : Fin branches) → TM (sizes i)) (bound : ∀ i, sizes i ≤ width)
    (q : Fin n) (i : Fin branches) (hexit : exits q = some i)
    (input output : Tape) (budget : Nat) (result : HaltState)
    (h : steps (bodies i) ⟨.running (bodies i).start,input⟩ budget = ⟨.halted result,output⟩) :
    ∃ k, k ≤ budget+1 ∧ steps (machine source exits bodies bound)
      ⟨.running (sourceState n branches width q),input⟩ k = ⟨.halted result,output⟩ := by
  obtain ⟨j,hj,ht⟩ := Subroutine.bounded_run (bodies i) (machine source exits bodies bound)
    (branchState n bound i) MachineState.halted
    (branch_transition source exits bodies bound i) input output budget result h
  refine ⟨1+j,by omega,?_⟩
  rw [steps_add]
  have he : steps (machine source exits bodies bound)
      ⟨.running (sourceState n branches width q),input⟩ 1 =
      ⟨.running (branchState n bound i (bodies i).start),input⟩ := by
    simp [steps,step,exit_transition source exits bodies bound q _ i hexit,
      Tape.write,Tape.read,applyMove]
  rw [he,ht]

end PNP.TM.FiniteDispatch
