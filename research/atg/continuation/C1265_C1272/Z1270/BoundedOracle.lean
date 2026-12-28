import Std
set_option autoImplicit false
namespace Z1270

-- Absence of valid candidate is truthful on an unsatisfiable prompt.
theorem negative_case {Formula Witness : Type}
    (Val : Formula → Witness → Prop) (f : Formula)
    (answer : Bool) (positiveSound : answer = true → ∃ w, Val f w)
    (unsat : ¬ ∃ w, Val f w) :
    answer = false := by
  cases h : answer
  · rfl
  · exact False.elim (unsat (positiveSound h))

-- Inclusion of a genuine candidate ensures positive bit, independently
-- of the underlying oracle computation.
theorem positive_case {Formula Witness : Type}
    (Val : Formula → Witness → Prop) (f : Formula) (w : Witness)
    (answer : Bool) (valid : Val f w)
    (included : Val f w → answer = true) :
    answer = true := included valid

-- Adaptive next oracle query agrees once its preceding bitstring agrees.
theorem next_prompt {State Formula : Type}
    (query : State → List Bool → Formula) (s t : State)
    (a b : List Bool) (stateEq : s=t) (answersEq : a=b) :
    query s a = query t b := by
  rw [stateEq, answersEq]

-- Finite nested refinement preserves earlier truth and current truth.
theorem refine_truth {Degree : Type} (S T : Degree → Prop)
    (old new : Degree → Prop)
    (subset : ∀ d, T d → S d)
    (oldTrue : ∀ d, S d → old d)
    (newTrue : ∀ d, T d → new d) :
    ∀ d, T d → old d ∧ new d :=
  fun d hd => ⟨oldTrue d (subset d hd), newTrue d hd⟩

-- Fixed substage arithmetic stays finite in a fixed learner.
theorem stage_slots (r q i s : Nat)
    (hi : i < r) (hs : s < q+1) :
    i*(q+1)+s < r*(q+1) := by
  have h : i+1 ≤ r := Nat.succ_le_of_lt hi
  have hm := Nat.mul_le_mul_right (q+1) h
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

#print axioms negative_case
#print axioms positive_case
#print axioms next_prompt
#print axioms refine_truth
#print axioms stage_slots
end Z1270
