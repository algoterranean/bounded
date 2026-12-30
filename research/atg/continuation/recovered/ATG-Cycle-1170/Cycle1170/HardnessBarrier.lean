import Std
set_option autoImplicit false
namespace Cycle1170

-- If a finite batch of genuine positive test instances is never missed,
-- every element of the batch is solved.
theorem some_failure {α : Type} (xs : List α) (ok : α → Prop)
    (h : ¬ ∀ x, x ∈ xs → ok x) :
    ∃ x, x ∈ xs ∧ ¬ ok x := by
  classical
  by_cases hbad : ∃ x, x ∈ xs ∧ ¬ ok x
  · exact hbad
  · exact False.elim (h (fun x hx => by
      by_cases hxok : ok x
      · exact hxok
      · exact False.elim (hbad ⟨x,hx,hxok⟩)))

def firstBad {α : Type} (ok : α → Bool) : List α → Option α
  | [] => none
  | x::xs => if ok x then firstBad ok xs else some x

theorem returned_bad {α : Type} (ok : α → Bool) (xs : List α) (x : α)
    (h : firstBad ok xs = some x) : x ∈ xs ∧ ok x = false := by
  induction xs with
  | nil => simp [firstBad] at h
  | cons a xs ih =>
    cases ha : ok a with
    | false =>
      simp [firstBad,ha] at h
      subst x
      simp [ha]
    | true =>
      have ht : firstBad ok xs = some x := by simpa [firstBad,ha] using h
      exact ⟨List.mem_cons_of_mem a (ih ht).1,(ih ht).2⟩

theorem finds_bad {α : Type} (ok : α → Bool) (xs : List α) (x : α)
    (h : x ∈ xs) (hx : ok x = false) :
    ∃ y, firstBad ok xs = some y := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    cases ha : ok a with
    | false => exact ⟨a,by simp [firstBad,ha]⟩
    | true =>
      rcases List.mem_cons.mp h with rfl | hm
      · simp [ha] at hx
      · obtain ⟨y,hy⟩ := ih hm
        exact ⟨y,by simpa [firstBad,ha] using hy⟩

theorem split_budget (u v K : Nat) :
    2^(K*(u+v)) = 2^(K*u) * 2^(K*v) := by
  rw [Nat.mul_add,Nat.pow_add]

theorem bounded_budget (u v K r : Nat) (hr : r ≤ K*(u+v)) :
    2^r ≤ 2^(K*u) * 2^(K*v) := by
  rw [← split_budget]
  exact Nat.pow_le_pow_right (by decide) hr

-- Existential short failure directly contradicts a perfect prefix.
theorem not_perfect {α : Type} (size : α → Nat) (ok : α → Prop)
    (N H : Nat) (hh : N ≤ H) (x : α) (hx : size x ≤ N)
    (hbad : ¬ ok x) :
    ¬ (∀ y, size y ≤ H → ok y) := by
  intro h
  exact hbad (h x (Nat.le_trans hx hh))

-- Padding of the inversion test uses only the genuine known witness.
theorem inverter_from_search {α β γ : Type}
    (f : α → β) (F : β → γ) (valid : γ → α → Prop)
    (solver : γ → α)
    (sound : ∀ y a, valid (F y) a → f a = y)
    (x : α) (h : valid (F (f x)) (solver (F (f x)))) :
    f (solver (F (f x))) = f x := sound _ _ h

#print axioms some_failure
#print axioms returned_bad
#print axioms finds_bad
#print axioms split_budget
#print axioms bounded_budget
#print axioms not_perfect
#print axioms inverter_from_search
end Cycle1170
