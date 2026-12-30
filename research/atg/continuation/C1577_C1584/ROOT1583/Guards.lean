import Lean
namespace Root1583
theorem packed_exclusion {A K I : Type} (valA : A → Prop) (valK : I → K → Prop)
    (negative : ∀ i w, ¬ valK i w)
    (route : ∀ x, valA x → ∃ i w, valK i w) : ∀ x, ¬ valA x := by
  intro x hx
  rcases route x hx with ⟨i,w,h⟩
  exact negative i w h
theorem guarded_packed_exclusion {A K I : Type} (guard : Prop)
    (valA : A → Prop) (valK : I → K → Prop)
    (noguard : guard → ∀ i w, ¬ valK i w)
    (route : guard → ∀ x, valA x → ∃ i w, valK i w)
    (g : guard) : ∀ x, ¬ valA x :=
  packed_exclusion valA valK (noguard g) (route g)
theorem no_safe (sat no pass : Prop)
    (safe : no → ¬ sat) (no_pass : no → ¬ sat → pass)
    (yes_pass : ¬ no → sat → pass) (fail : ¬ pass) : ¬ no ∧ ¬ sat := by
  classical
  have hn : ¬ no := fun h => fail (no_pass h (safe h))
  exact ⟨hn,fun hs => fail (yes_pass hn hs)⟩
theorem proof_escape {P : Type} (eligible : P → Prop) (no : Prop)
    (detect : ∀ p, eligible p → no) (no_fail : ¬ no) : ∀ p, ¬ eligible p :=
  fun p hp => no_fail (detect p hp)
#print axioms packed_exclusion
#print axioms guarded_packed_exclusion
#print axioms no_safe
#print axioms proof_escape
end Root1583
