import Std
namespace G1940

theorem earlier_block {W : Type} (idx : W → Nat) (lt : W → W → Prop)
    (later_not_earlier : ∀ x y, idx y < idx x → ¬lt x y)
    (z w : W) (h : lt z w) : idx z < idx w ∨ idx z = idx w := by
  have hle : idx z ≤ idx w := Nat.le_of_not_gt (fun hg => later_not_earlier z w hg h)
  omega

theorem comparator_transport {W : Type} (idx : W → Nat) (lt : W → W → Prop)
    (Val : W → Prop) (Terminal Error : Prop)
    (w : W) (ordered : ∀ z, lt z w → idx z < idx w ∨ idx z = idx w)
    (old : ∀ z, Val z → idx z < idx w → Terminal)
    (min_or_error : ∀ z, Val z → idx z = idx w → lt z w → Error)
    (z : W) (hz : Val z) (hl : lt z w) : Terminal ∨ Error := by
  rcases ordered z hl with h | h
  · exact Or.inl (old z hz h)
  · exact Or.inr (min_or_error z hz h hl)

theorem greedy_no_smaller {W I : Type} (Val : W → Prop) (lt : W → W → Prop)
    (Feasible Rejected : I → Prop) (w : W)
    (firstDifference : ∀ z, Val z → lt z w → ∃ i, Feasible i ∧ Rejected i)
    (rejectionSound : ∀ i, Rejected i → ¬Feasible i) :
    ∀ z, Val z → ¬lt z w := by
  intro z hz hl
  obtain ⟨i,hf,hr⟩ := firstDifference z hz hl
  exact rejectionSound i hr hf

theorem fallback_conflict {W C : Type} (Val : W → Prop) (lt : W → W → Prop)
    (NegLess : W → C → Prop) (safe : ∀ w c, NegLess w c → ∀ z, Val z → ¬lt z w)
    (z w : W) (hz : Val z) (hl : lt z w) : ∀ c, ¬NegLess w c := by
  intro c hc; exact safe w c hc z hz hl

theorem half_dense_count (m : Nat) : 2^m + 2^m = 2^(m+1) := by
  rw [Nat.pow_succ]
  omega

#print axioms earlier_block
#print axioms comparator_transport
#print axioms greedy_no_smaller
#print axioms fallback_conflict
#print axioms half_dense_count
end G1940
