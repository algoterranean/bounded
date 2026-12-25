import Std

/- PI-17. The response on the original input determines all overwrite values.
   The kth overwrite either does nothing or flips that endpoint. Flipping the
   kth coordinate in the original input commutes with fixing earlier disjoint
   coordinates at the original response. The step premise is this last fact
   combined with the Boolean alternative. No probability or circuit axioms. -/
namespace TrackA
variable {X Y : Type}

theorem adjacent_change (y : Nat → Y) (n : Nat) (h : y 0 ≠ y n) :
    ∃ i, i < n ∧ y i ≠ y (i+1) := by
  induction n with
  | zero => exact False.elim (h rfl)
  | succ n ih =>
    by_cases e : y 0 = y n
    · exact ⟨n, Nat.lt_succ_self n, fun s => h (e.trans s)⟩
    · obtain ⟨i, hi, ne⟩ := ih e
      exact ⟨i, Nat.lt_succ_of_lt hi, ne⟩

def editedResponse (f : X → Y) (edit : Nat → Y → X → X) (i : Nat) (x : X) : Y :=
  f (edit i (f x) x)

theorem endpoint_list (f : X → Y) (edit : Nat → Y → X → X)
    (flip : Nat → X → X) (x : X) (n : Nat)
    (start : edit 0 (f x) x = x)
    (finish : f x ≠ editedResponse f edit n x)
    (step : ∀ i, i < n →
      edit (i+1) (f x) x = edit i (f x) x ∨
      edit (i+1) (f x) x = edit i (f x) (flip i x)) :
    ∃ i, i < n ∧ (f x ≠ f (flip i x) ∨
      editedResponse f edit i x ≠ editedResponse f edit i (flip i x)) := by
  have h : editedResponse f edit 0 x ≠ editedResponse f edit n x := by
    simpa only [editedResponse, start] using finish
  obtain ⟨i, hi, ne⟩ := adjacent_change (fun j => editedResponse f edit j x) n h
  refine ⟨i, hi, ?_⟩
  change f (edit i (f x) x) ≠ f (edit (i+1) (f x) x) at ne
  rcases step i hi with same | changed
  · exact False.elim (ne (congrArg f same.symm))
  · by_cases e : f x = f (flip i x)
    · right
      rw [changed] at ne
      unfold editedResponse
      rw [← e]
      exact ne
    · exact Or.inl e

#print axioms adjacent_change
#print axioms endpoint_list
end TrackA
