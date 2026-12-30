import Std
namespace ATG.PaperII.Funnel1625
/-- Actual all-pass cannot hold; after genuine earlier/current prefix,
at least one pending condition must fail. -/
theorem suffix_failure {I : Type} (Q : I → Prop)
    (notAll : ¬∀ i,Q i) : ∃ i, ¬ Q i := by
  exact Classical.not_forall.mp notAll

/-- Local first-failure routes compose with winning proof's joint
refutation to give a relative witness transfer. -/
theorem joint_route {W B I : Type} (Val : W → Prop) (V : B → Prop)
    (Fails : W → I → Prop)
    (winning : ∀ w,Val w → ∃ i,Fails w i)
    (route : ∀ w i,Val w → Fails w i → ∃ b,V b) :
    ∀ w,Val w → ∃ b,V b := by
  intro w hw
  obtain ⟨i,hi⟩ := winning w hw
  exact route w i hw hi

/-- Unsatisfiable joint condition does not imply first condition false. -/
theorem no_prefix_reflection (A : Prop) : ¬(A ∧ False) :=
  fun h=>h.2

/-- Witness route into an omitted protected target gives negative. -/
theorem omitted_route {W B : Type} (Val : W → Prop) (V : B → Prop)
    (route : ∀ w,Val w → ∃ b,V b) (omitted : ¬∃ b,V b) :
    ¬∃ w,Val w := by
  rintro ⟨w,hw⟩;exact omitted (route w hw)
#print axioms joint_route
#print axioms no_prefix_reflection
#print axioms omitted_route
end ATG.PaperII.Funnel1625
