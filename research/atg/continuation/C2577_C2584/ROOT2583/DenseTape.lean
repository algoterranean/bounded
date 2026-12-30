import Std
namespace DenseTape2583

/-- Integer-scaled probabilities, each child estimate within e.
No monotonicity assumption on the approximation answers. -/
theorem select_left (p l r a b e : Nat)
    (average : 2*p=l+r)
    (_leftLow : l≤a+e) (leftHigh : a≤l+e)
    (rightLow : r≤b+e) (choose : b≤a) : p≤l+2*e := by
  omega

theorem select_right (p l r a b e : Nat)
    (average : 2*p=l+r)
    (leftLow : l≤a+e)
    (rightLow : r≤b+e) (rightHigh : b≤r+e)
    (choose : a≤b) : p≤r+2*e := by
  omega

/-- Each chosen child loses at most delta in the scaled probability;
exact accounting over the full paid random-tape length. -/
theorem accumulated_margin (p : Nat→Nat) (delta : Nat)
    (h : ∀ i, p i ≤ p (i+1)+delta) :
    ∀ i, p 0≤p i+i*delta := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have hi := h i
    rw [Nat.succ_mul]
    omega

theorem positive_leaf (p : Nat→Nat) (delta B : Nat)
    (h : ∀ i, p i≤p (i+1)+delta)
    (budget : B*delta<p 0) : 0<p B := by
  have hm:=accumulated_margin p delta h B
  omega

/-- A finite set of individual failure events cannot cover an entire
common seed interval if cardinalities sum to less than interval size. -/
theorem common_seed (total unionBad : Nat) (counts : List Nat)
    (unionBound : unionBad≤counts.sum) (small : counts.sum<total) :
    unionBad<total := by omega

/-- A successful output obtained by testing generated tapes is an
actual verified pack, not a probabilistic new receipt type. -/
theorem accepted_output {R Pack : Type} (run : R → Pack)
    (accept : Pack → Bool) (tapes : List R) (hit : R)
    (h : hit∈tapes) (ok : accept (run hit)=true) :
    ∃ p, p∈tapes.map run ∧ accept p=true := by
  exact ⟨run hit,List.mem_map.mpr ⟨hit,h,rfl⟩,ok⟩

#print axioms select_left
#print axioms select_right
#print axioms accumulated_margin
#print axioms positive_leaf
#print axioms common_seed
#print axioms accepted_output
end DenseTape2583
