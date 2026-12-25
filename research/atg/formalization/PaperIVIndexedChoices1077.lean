import PaperIVCoordinate1077
namespace ATG.PaperIVCoordinate1077
/-! Indexed choices, independent of equal or zero weights.
The exact count does not collapse repeated list positions. -/

def masks : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (masks n).map (false :: ·) ++ (masks n).map (true :: ·)

def weightedSum : List ℕ → List Bool → ℕ
  | w :: ws, true :: bs => w + weightedSum ws bs
  | _ :: ws, false :: bs => weightedSum ws bs
  | _, _ => 0

theorem mem_masks_iff (n : ℕ) (bs : List Bool) :
    bs ∈ masks n ↔ bs.length = n := by
  induction n generalizing bs with
  | zero => simp [masks]
  | succ n ih =>
    cases bs with
    | nil => simp [masks]
    | cons b bs =>
      cases b <;> simp [masks, ih]

theorem masks_nodup (n : ℕ) : (masks n).Nodup := by
  induction n with
  | zero => simp [masks]
  | succ n ih =>
    simp only [masks, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.Nodup.map (fun _ _ h => (List.cons.inj h).2) ih
    · exact List.Nodup.map (fun _ _ h => (List.cons.inj h).2) ih
    · simp only [List.mem_map]
      intro a ⟨x, _, hx⟩ b ⟨y, _, hy⟩ h
      cases hx.trans (h.trans hy.symm)

theorem masks_sum_exact (ws : List ℕ) :
    (masks ws.length).map (weightedSum ws) = subsetSums ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.length_cons, masks, subsetSums, List.map_append, List.map_map,
      Function.comp_def, weightedSum, ih]
    rw [← ih, List.map_map]
    rfl

theorem indexed_count_exact (ws : List ℕ) (b : ℕ) :
    subsetCount ws b =
      ((masks ws.length).filter fun bs => weightedSum ws bs == b).length := by
  unfold subsetCount
  rw [← masks_sum_exact]
  rw [List.filter_map, List.length_map]
  rfl

theorem index_selection_coefficient {R : Type*} [CommSemiring R]
    (ws : List ℕ) (b : ℕ) :
    (generating (R := R) ws).coeff b =
      (((masks ws.length).filter fun bs => weightedSum ws bs == b).length : R) := by
  rw [coefficient_is_count,indexed_count_exact]

/-- Two different masks are distinct even if their weights have the same sum. -/
theorem genuine_mask_card (n : ℕ) : (masks n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [masks,List.length_append,List.length_map,ih,pow_succ]; omega

#print axioms mem_masks_iff
#print axioms masks_nodup
#print axioms masks_sum_exact
#print axioms indexed_count_exact
#print axioms index_selection_coefficient
#print axioms genuine_mask_card
end ATG.PaperIVCoordinate1077
