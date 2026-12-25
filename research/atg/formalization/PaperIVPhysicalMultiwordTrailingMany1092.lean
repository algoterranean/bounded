import PaperIVPhysicalMultiwordTrailing1092
namespace ATG.PaperIVPhysical1092
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVPhysical1091

theorem row_loop_trailing_many (L : List Symbol) (j k : Nat) (taken : List Bool)
    (rows : List (List Bool)) (rest : List Bool)
    (hne:rows≠[]) (hw:∀ w∈rows,w.length=k) (hrst:rest≠[]) :
    ∃ s≤rowsBudget taken.length k j rows.length,
      (steps rowLoop (rowStart L rows.length j k taken (rows.flatMap id++rest)) s).state=.halted .reject := by
  induction rows generalizing taken j with
  | nil => contradiction
  | cons a rows ih =>
    have ha := hw a (by simp)
    have hrest : ∀ w∈rows,w.length=k := by intro w hm; exact hw w (by simp [hm])
    cases rows with
    | nil =>
      obtain ⟨s,hs,h⟩ := row_loop_last_trailing L j taken a rest hrst
      rw [ha] at hs h
      exact ⟨s,by simpa [rowsBudget] using le_trans hs (Nat.le_add_right _ 1),by simpa using h⟩
    | cons b bs =>
      let tail := (b::bs).flatMap id++rest
      have he := row_body_more L bs.length j taken a tail
      rw [ha] at he
      obtain ⟨s,hs,h⟩ := row_loop_restart (rowStart L (bs.length+2) j k taken (a++tail))
        rfl (moreTicks taken.length k j) (by rw [he])
      rw [he] at h
      obtain ⟨u,hu,hr⟩ := ih (j+1) (taken++a) (by simp) hrest
      refine ⟨s+u,?_,?_⟩
      · simp only [List.length_cons]
        rw [rowsBudget]
        simp only [List.length_append,ha,List.length_cons] at hu
        have hx : moreTicks taken.length k j≤lastTicks taken.length k j := by unfold moreTicks lastTicks; omega
        omega
      · unfold tail at h
        simp only [List.length_cons,List.flatMap_cons,id_eq,List.append_assoc] at *
        rw [show bs.length+1+1=bs.length+2 by omega,steps_add,h]
        change (steps rowLoop (rowStart L (bs.length+1) (j+1) k (taken++a) (b++(bs.flatMap id++rest))) u).state=_
        simpa [List.append_assoc] using hr

theorem row_loop_trailing_polynomial (L : List Symbol) (k : Nat) (rows : List (List Bool))
    (rest : List Bool) (hne:rows≠[]) (hw:∀ w∈rows,w.length=k) (hrst:rest≠[]) :
    ∃ s≤100*(parserSize rows.length k+1)^3,
      (steps rowLoop (rowStart L rows.length 0 k [] (rows.flatMap id++rest)) s).state=.halted .reject := by
  obtain ⟨s,hs,he⟩ := row_loop_trailing_many L 0 k [] rows rest hne hw hrst
  exact ⟨s,le_trans hs (parserBudget_cubic _ _),he⟩

#print axioms row_loop_trailing_many
#print axioms row_loop_trailing_polynomial
end ATG.PaperIVPhysical1092
