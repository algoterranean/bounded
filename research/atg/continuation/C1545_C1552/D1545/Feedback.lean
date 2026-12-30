import Std
namespace ATG.PaperII.Feedback1545
/-- Forward witness transport prevents a positive-to-negative transition. -/
theorem forbids_negative {W V : Type} (P : W → Prop) (Q : V → Prop)
    (transport : ∀ w, P w → ∃ v, Q v) (oldPositive : ∃ w,P w) :
    ∃ v,Q v := by
  obtain ⟨w,hw⟩ := oldPositive
  exact transport w hw

/-- The actual source feedback bit fixed point implies all selected checks
when a verdict matching represented witness existence suffices. -/
theorem fixed_all {I : Type} (mask truth : I → Bool) (Q : I → Prop)
    (pass : ∀ i, mask i = truth i → Q i) (fixed : mask = truth) :
    ∀ i,Q i := fun i => pass i (congrFun fixed i)

/-- Along a gauge-compatible directed edge the corresponding sign
is the XOR of the endpoint gauges. Two composable edges preserve this. -/
theorem gauge_compose (a b c x y : Bool)
    (h : x = (a != b)) (k : y = (b != c)) :
    (x != y) = (a != c) := by
  subst x; subst y
  cases a <;> cases b <;> cases c <;> decide

theorem negative_loop_impossible (a x : Bool)
    (h : x = (a != a)) : x = false := by
  subst x
  cases a <;> decide

/-- A positive two-cycle after one sign-switch. -/
theorem balanced_example : ∃ a b : Bool, a = !b ∧ b = !a :=
  ⟨false,true,rfl,rfl⟩

theorem negative_example : ¬ ∃ a b : Bool, a=b ∧ b = !a := by
  rintro ⟨a,b,h,k⟩
  subst b
  cases a <;> contradiction
#print axioms forbids_negative
#print axioms fixed_all
#print axioms gauge_compose
end ATG.PaperII.Feedback1545
