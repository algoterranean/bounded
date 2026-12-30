import Std
namespace Latch3169
/-- Gate each remaining actual checker by the conjunction of all
earlier actual checks. Guarded queries have an unconditional passing
reply (for legal machine and degree). -/
def latch : List Bool → List Bool
  | [] => []
  | true::xs => true::latch xs
  | false::xs => false::xs.map (fun _ => true)

theorem length_latch (xs : List Bool) : (latch xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [latch, ih]

theorem false_count_latch (xs : List Bool) :
    (latch xs).count false = if false ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp [latch]
  | cons a xs ih =>
    cases a
    · simp [latch, List.count_eq_length_filter]
    · simpa [latch] using ih

theorem unique_failure (xs : List Bool) (h : false ∈ xs) :
    (latch xs).count false = 1 := by simp [false_count_latch,h]

theorem allpass_latch (xs : List Bool) :
    false ∉ latch xs ↔ false ∉ xs := by
  induction xs with
  | nil => simp [latch]
  | cons a xs ih => cases a <;> simp [latch,ih]

theorem latch_critical (a b : List Bool) (h : false ∉ a) :
    latch (a ++ false::b) = a ++ false::(b.map (fun _=>true)) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    cases x
    · simp at h
    · simp [latch, ih (by simpa using h)]

/-- Original source winner on every suffix input, even preceding
record words that are arbitrary. Boolean helper only; actual W-term
construction and KPT proof are external. -/
theorem splice_winner (p s : List Bool) (h : false ∈ s) :
    (latch (p ++ s)).count false = 1 := by
  apply unique_failure
  simp [h]

/-- Exact single failure at a distinguished stage means that deleting
that corresponding disjunct from the fixed trace cannot certify it. -/
theorem critical_others_pass (i n : Nat) (x : Nat → Bool)
    (h : x i = false) (hh : ∀ j, j < n → j ≠ i → x j = true) :
    x i = false ∧ (∃ j, j < n ∧ j ≠ i ∧ x j = false) = False := by
  refine ⟨h, ?_⟩
  apply propext; constructor
  · rintro ⟨j,hjn,hji,hfail⟩
    have ht := hh j hjn hji
    rw [ht] at hfail
    contradiction
  · exact False.elim

#print axioms length_latch
#print axioms false_count_latch
#print axioms unique_failure
#print axioms allpass_latch
#print axioms latch_critical
#print axioms splice_winner
#print axioms critical_others_pass
end Latch3169
