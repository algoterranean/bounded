import Std
namespace Z1812
theorem split_count (m l r : Nat) (hl : l ≤ 2^m-1) (hr : r ≤ 2^m-1) :
    l+1+r ≤ 2^(m+1)-1 := by
  have hp : 0 < (2:Nat)^m := Nat.pow_pos (by decide)
  rw [Nat.pow_succ]
  omega

theorem max_visit_unique (pos : Nat → Nat) (m : Nat)
    (bound : ∀ i, pos i ≤ m)
    (sep : ∀ i j, i<j → pos i = pos j → ∃ k, i<k ∧ k<j ∧ pos i < pos k)
    (i j : Nat) (hi : pos i = m) (hj : pos j = m) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · obtain ⟨k,_,_,hk⟩ := sep i j h (hi.trans hj.symm)
    have := bound k
    omega
  · exact h
  · obtain ⟨k,_,_,hk⟩ := sep j i h (hj.trans hi.symm)
    have := bound k
    omega

theorem forward_shrink (L h : Nat) (low : h < L/2) : h < L := by omega

theorem fixed_snapshot_recover {Nonce Witness State : Type}
    (build : Witness → State) (replay : State → Nonce)
    (w : Witness) (n : Nonce) (recover : replay (build w) = n) :
    n = (fun x => replay (build x)) w := recover.symm

#print axioms split_count
#print axioms max_visit_unique
#print axioms forward_shrink
#print axioms fixed_snapshot_recover
end Z1812
