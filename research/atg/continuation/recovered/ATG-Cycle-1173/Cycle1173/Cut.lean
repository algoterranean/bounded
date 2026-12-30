import Std
set_option autoImplicit false
namespace Cycle1173

-- Expansiveness alone (not full monotonicity) suffices for exact cap evaluation.
theorem cap_apply (h : Nat → Nat) (hexp : ∀ x, x ≤ h x) (c x : Nat) :
    min c (h (min c x)) = min c (h x) := by
  by_cases hc : x ≤ c
  · rw [Nat.min_eq_right hc]
  · have hx : c ≤ x := by omega
    rw [Nat.min_eq_left hx, Nat.min_eq_left (hexp c),
      Nat.min_eq_left (Nat.le_trans hx (hexp x))]

-- A clock row's genuine marker physically supplies the next threshold.
theorem row_reaches_next (b d tau w : Nat) (hd : b+1 ≤ d)
    (hw : w = (d+1)*(tau+1)+1) : b+1 ≤ w := by
  rw [hw]
  have h : d+1 ≤ (d+1)*(tau+1) := by
    calc
      d+1 = (d+1)*1 := by simp
      _ ≤ (d+1)*(tau+1) := Nat.mul_le_mul_left _ (by omega)
  omega

def InUnion (b : Nat → Nat) (x : Nat) : Prop :=
  ∃ k, x ≤ b k

-- Any witness bound dominated by the next cut threshold remains in the cut.
theorem mapped_in_union 
    (b : Nat → Nat) (H : Nat → Nat) (mono : ∀ a c, a ≤ c → H a ≤ H c)
    (next : ∀ k, H (b k) ≤ b (k+1)) (x : Nat) (hx : InUnion b x) :
    InUnion b (H x) := by
  obtain ⟨k,hk⟩ := hx
  exact ⟨k+1,Nat.le_trans (mono _ _ hk) (next k)⟩

theorem bounded_in_union 
    (b : Nat → Nat) (x y : Nat) (hx : InUnion b x) (hy : y ≤ x) :
    InUnion b y := by
  obtain ⟨k,hk⟩ := hx
  exact ⟨k,Nat.le_trans hy hk⟩

-- Every standard tier being reached implies no greatest *standard* tier.
theorem no_greatest_standard (reachable : Nat → Prop)
    (h : ∀ j, reachable j) :
    ¬ ∃ j, reachable j ∧ ∀ k, reachable k → k ≤ j := by
  rintro ⟨j,_,hm⟩
  have hbad := hm (j+1) (h (j+1))
  omega

-- Local closure of a finite-parameter hull under complete records
-- can step to a strictly longer threshold if it is reached.
theorem reach_successor (reachable : Nat → Prop)
    (t : Nat)
    (move : ∀ i, i<t → reachable i → reachable (i+1))
    (i : Nat) (hi : i<t) (h : reachable i) :
    reachable (i+1) :=
  move i hi h

-- A supplied upper bound dominates all components of a counterexample
-- without giving a uniform search algorithm.
theorem counterexample_in_cut 
    (b : Nat → Nat) (H : Nat → Nat)
    (mono : ∀ a c, a ≤ c → H a ≤ H c)
    (next : ∀ k, H (b k) ≤ b (k+1))
    (size x : Nat) (hsize : InUnion b size) (hbound : x ≤ H size) :
    InUnion b x :=
  bounded_in_union b _ _ (mapped_in_union b H mono next _ hsize) hbound

#print axioms cap_apply
#print axioms row_reaches_next
#print axioms mapped_in_union
#print axioms bounded_in_union
#print axioms no_greatest_standard
#print axioms reach_successor
#print axioms counterexample_in_cut
end Cycle1173
