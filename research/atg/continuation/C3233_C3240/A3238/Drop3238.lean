import Std
namespace A3238
/-- Every coordinate bit of a characteristic-two CP contraction is XOR of
term contribution bits. Annihilated pivot terms can literally be deleted. -/
def xorSum (xs : List α) (bit : α → Bool) : Bool :=
  xs.foldr (fun x b => bit x != b) false

theorem drop_zero (xs : List α) (pivot bit : α → Bool)
    (ann : ∀ x ∈ xs, pivot x = true → bit x = false) :
    xorSum (xs.filter (fun x => !pivot x)) bit = xorSum xs bit := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hrest : ∀ y ∈ xs, pivot y = true → bit y = false :=
      fun y hy => ann y (List.mem_cons_of_mem x hy)
    cases hp : pivot x
    · simp [xorSum,List.filter_cons,hp] at *
      exact ih hrest
    · have hx := ann x (by simp) hp
      simp [xorSum,List.filter_cons,hp,hx] at *
      exact ih hrest

#print axioms drop_zero
end A3238
