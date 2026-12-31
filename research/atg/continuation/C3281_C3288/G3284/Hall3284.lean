import Std
namespace G3284

/-- If fewer than the Hall destruction threshold are deleted, each
    neighborhood retains at least a demand set's cardinality. -/
theorem survive (dem nb deleted threshold : Nat)
    (base : dem ≤ nb) (h : threshold ≤ nb-dem+1)
    (few : deleted < threshold) : dem ≤ nb-deleted := by omega

/-- Deleting exactly the slack + one from a minimum neighborhood
    leaves one fewer than the size of its demand set. -/
theorem exact_destruct (dem nb threshold : Nat)
    (nonempty : 0<dem) (base : dem≤nb)
    (eq : threshold=nb-dem+1) :
    threshold≤nb ∧ nb-threshold=dem-1 ∧ nb-threshold<dem := by omega

/-- The forced min cut costs size of outside-left plus inside-neighborhood. -/
theorem cut_slack (left dem nb cut : Nat)
    (hs : dem≤left) (hall : dem≤nb)
    (defn : cut=left-dem+nb) :
    cut-left+1=nb-dem+1 := by omega

theorem deletion_count {α : Type} (xs : List α) (bad : α→Bool) :
    (xs.filter (!bad ·)).length + (xs.filter bad).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hx : bad x <;> simp [hx,ih] <;> omega

theorem retained_capacity {α : Type} (xs : List α) (bad : α→Bool)
    (dem threshold : Nat)
    (base : dem≤xs.length)
    (h : threshold≤xs.length-dem+1)
    (few : (xs.filter bad).length < threshold) :
    dem≤(xs.filter (!bad ·)).length := by
  have hh := deletion_count xs bad
  omega

/-- A verified Hall obstruction's excess missingness is its
    local matching deficit minus one, hence at most global deficit minus one. -/
theorem local_slack (dem nb missing δ : Nat)
    (hall : dem ≤ nb) (inside : missing ≤ nb)
    (blocked : nb-missing < dem)
    (deficit : dem-(nb-missing) ≤ δ) :
    nb-dem+1 ≤ missing ∧
    missing-(nb-dem+1) = dem-(nb-missing)-1 ∧
    missing-(nb-dem+1) < δ := by omega

#print axioms survive
#print axioms exact_destruct
#print axioms cut_slack
#print axioms deletion_count
#print axioms retained_capacity
#print axioms local_slack
end G3284
