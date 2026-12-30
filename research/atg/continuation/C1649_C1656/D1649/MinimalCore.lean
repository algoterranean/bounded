import Std
namespace ATG.PaperII.MinimalCore1649

/-- A total YES source asks an impossible second key after a valid first
answer, otherwise a satisfiable key. -/
def q2 (v t : Bool) : Bool := (!v) && t

theorem joint_unsat (v t : Bool) : ¬(v = true ∧ q2 v t = true) := by
  cases v <;> simp [q2]

theorem each_essential :
    (∃ v t : Bool, v = true ∧ q2 v t = false) ∧
    (∃ v t : Bool, v = false ∧ q2 v t = true) := by
  exact ⟨⟨true,false,rfl,rfl⟩,⟨false,true,rfl,rfl⟩⟩

/-- The genuine protected extension refutes any protected-or-roster
funnel for its represented witness. -/
theorem no_funnel {W B I : Type} (Val : W → Prop) (Target : B → Prop)
    (cand : I → W) (actual : ∃ w,Val w)
    (omitted : ¬∃ b,Target b) (emptyRoster : ∀ i,¬Val (cand i)) :
    ¬(∀ w, Val w → (∃ b,Target b) ∨ (∃ i,Val (cand i))) := by
  intro h
  obtain ⟨w,hw⟩ := actual
  rcases h w hw with hp|hr
  · exact omitted hp
  · obtain ⟨i,hi⟩ := hr
    exact emptyRoster i hi

#print axioms joint_unsat
#print axioms each_essential
#print axioms no_funnel
end ATG.PaperII.MinimalCore1649
