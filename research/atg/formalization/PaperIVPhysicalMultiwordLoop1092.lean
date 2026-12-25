import PaperIVPhysicalMultiwordBody1092
namespace ATG.PaperIVPhysical1092
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVPhysical1091

def rowLoop : TM 22 := loop_with_exit rowBody .blank

theorem body_blank_reject (c : Config 22)
    (hs:c.state=.running rowBody.start) (hb:c.tape.read=.blank) :
    (step rowBody c).state=.halted .reject := by
  unfold step
  rw [hs,hb]
  rfl

theorem loop_exit_blank (T : Tape) (h:T.read=.blank) :
    step rowLoop ⟨.running rowLoop.start,T⟩=⟨.halted .accept,T⟩ := by
  cases T with
  | mk L head R =>
    change head=.blank at h
    subst head; rfl

/-- Exact physical loop restart using the first accepting body clock,
bounded by any already proved accepting clock for that body. A
premature exit is impossible because the body rejects at a blank
start, contradicting its subsequent accepting run. -/
theorem row_loop_restart (c : Config 22) (hs:c.state=.running rowBody.start)
    (m : Nat) (hm:(steps rowBody c m).state=.halted .accept) :
    ∃ t≤m, steps rowLoop c t=
      ⟨.running rowLoop.start,(steps rowBody c m).tape⟩ := by
  classical
  let H : ∃ s, (steps rowBody c s).state=.halted .accept := ⟨m,hm⟩
  let t := Nat.find H
  have ht : t≤m := Nat.find_min' H hm
  have ha : (steps rowBody c t).state=.halted .accept := Nat.find_spec H
  have hp : 0<t := by
    by_contra hh
    have h0 : t=0 := by omega
    rw [h0,steps_zero,hs] at ha
    contradiction
  let j := t-1
  have hj : j+1=t := by omega
  have he : steps rowBody c m=steps rowBody c t := by
    rw [show m=t+(m-t) by omega,steps_add,halted_frozen _ _ ⟨_,ha⟩]
  have hr (i : Nat) (hi:i≤j) : ∃ q,(steps rowBody c i).state=.running q := by
    cases hc:(steps rowBody c i).state with
    | running q => exact ⟨q,rfl⟩
    | halted h =>
      have hx : steps rowBody c t=steps rowBody c i := by
        rw [show t=i+(t-i) by omega,steps_add,halted_frozen _ _ ⟨h,hc⟩]
      rw [hx,hc] at ha
      cases ha
      have hh : t ≤ i := Nat.find_min' H hc
      omega
  have hn (i : Nat) (hi:i≤j) :
      ¬ ((steps rowBody c i).state=.running rowBody.start ∧
         (steps rowBody c i).tape.read=.blank) := by
    intro ⟨h1,h2⟩
    have hx : (steps rowBody c (i+1)).state=.halted .reject := by
      rw [steps_succ]; exact body_blank_reject _ h1 h2
    have hz : steps rowBody c t=steps rowBody c (i+1) := by
      rw [show t=i+1+(t-(i+1)) by omega,steps_add,halted_frozen _ _ ⟨_,hx⟩]
    rw [hz,hx] at ha
    cases ha
  have hh := loop_with_exit_runs_body_then_loops rowBody .blank c j hr hn (by rwa [hj])
  rw [hj] at hh
  exact ⟨t,ht,by rw [he]; exact hh⟩

def rowsBudget (t k j : Nat) : Nat → Nat
  | 0=>1
  | n+1=>lastTicks t k j+rowsBudget (t+k) k (j+1) n

/-- One actual fixed 22-state machine (not an input-specific state table)
handles every positive number of complete equally-wide words with a
unary row count and width. The actual tape retains their original
concatenation in order, and accepts at the true trailing blank. -/
theorem row_loop_complete (L : List Symbol) (j k : Nat) (taken : List Bool)
    (rows : List (List Bool)) (hne:rows≠[]) (hw:∀ w∈rows,w.length=k) :
    ∃ s≤rowsBudget taken.length k j rows.length,
      steps rowLoop (rowStart L rows.length j k taken (rows.flatMap id)) s=
        ⟨.halted .accept,lastTape L (j+rows.length-1) k (taken++rows.flatMap id) []⟩ := by
  induction rows generalizing taken j with
  | nil => contradiction
  | cons a rows ih =>
    have ha := hw a (by simp)
    have hrest : ∀ w∈rows,w.length=k := by intro w hm; exact hw w (by simp [hm])
    cases rows with
    | nil =>
      simp only [List.length_cons,List.length_nil,List.flatMap_cons,id_eq,List.flatMap_nil,List.append_nil]
      have he := row_body_last L j taken a []
      rw [ha,List.append_nil] at he
      simp only [List.isEmpty_nil,if_true] at he
      obtain ⟨s,hs,h⟩ := row_loop_restart (rowStart L 1 j k taken a) rfl
        (lastTicks taken.length k j) (by rw [he])
      rw [he] at h
      refine ⟨s+1,by simp [rowsBudget]; omega,?_⟩
      rw [steps_succ,h]
      have hblank : (lastTape L j k (taken++a) []).read=.blank := rfl
      rw [loop_exit_blank _ hblank]
      simp
    | cons b bs =>
      let rest := (b::bs).flatMap id
      have he := row_body_more L bs.length j taken a rest
      rw [ha] at he
      obtain ⟨s,hs,h⟩ := row_loop_restart (rowStart L (bs.length+2) j k taken (a++rest))
        rfl (moreTicks taken.length k j) (by rw [he])
      rw [he] at h
      obtain ⟨u,hu,hr⟩ := ih (j+1) (taken++a) (by simp) hrest
      refine ⟨s+u,?_,?_⟩
      · simp only [List.length_cons]
        rw [rowsBudget]
        simp only [List.length_append,ha,List.length_cons] at hu
        have hx : moreTicks taken.length k j≤lastTicks taken.length k j := by unfold moreTicks lastTicks; omega
        omega
      · unfold rest at h
        simp only [List.length_cons,List.flatMap_cons,id_eq] at *
        rw [show bs.length+1+1=bs.length+2 by omega,steps_add,h]
        change steps rowLoop (rowStart L (bs.length+1) (j+1) k (taken++a) rest) u=_
        unfold rest
        simp only [List.flatMap_cons,id_eq]
        rw [hr,show j+1+(bs.length+1)-1=j+(bs.length+2)-1 by omega]
        simp [List.append_assoc]

#print axioms row_loop_restart
#print axioms row_loop_complete
end ATG.PaperIVPhysical1092
