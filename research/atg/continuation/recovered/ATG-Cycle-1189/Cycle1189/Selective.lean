import Std
set_option autoImplicit false
namespace Cycle1189

-- At the first not-fast-YES index, if the intended cut is closed under
-- successor at represented boundaries, the result must be positive.
theorem timeout_positive (Positive FastYes : Nat → Prop) (n : Nat)
    (hbase : Positive 0)
    (hprev : ∀ m, Positive m → Positive (m+1))
    (sound : ∀ m, FastYes m → Positive m)
    (before : ∀ m, m < n → FastYes m) :
    Positive n := by
  cases n with
  | zero => exact hbase
  | succ m => exact hprev m (sound m (before m (by omega)))

theorem timeout_cost (Positive : Nat → Prop)
    (time : Nat → Nat) (n cap : Nat) (hpos : Positive n)
    (notFast : ¬ (Positive n ∧ time n ≤ cap)) : cap < time n := by
  by_cases ht : time n ≤ cap
  · exact False.elim (notFast ⟨hpos,ht⟩)
  · omega

theorem no_uniform_bound (time : Nat → Nat) (n K : Nat)
    (h : K < time n) (bound : ∀ m, time m ≤ K) : False :=
  Nat.not_lt_of_ge (bound n) h

-- The recursion-theorem fixed point is an external construction; once supplied,
-- the timeout lower and proposed uniform modulus contradict one another.
theorem modulus_diagonal (time pick k idx : Nat → Nat)
    (low : ∀ K, K < time (pick K)) (upper : ∀ e, time (idx e) ≤ k e)
    (e : Nat) (fixed : idx e = pick (k e)) : False := by
  have h := upper e
  rw [fixed] at h
  exact Nat.not_lt_of_ge h (low (k e))

-- From a negative certificate relation, guarded fallback generators are sound
-- and cover every negative item that has a represented certificate.
def guard {F : Type} (P : Prop) [Decidable P] (f bot : F) : F :=
  if P then f else bot

theorem guarded_negative {F C : Type} (Sat : F → Prop)
    (R : F → C → Prop) (dec : ∀ f c, Decidable (R f c))
    (sound : ∀ f c, R f c → ¬ Sat f) (bot f : F) (c : C)
    (hbot : ¬ Sat bot) :
    ¬ Sat (@guard F (R f c) (dec f c) f bot) := by
  unfold guard
  split
  · exact sound f c (by assumption)
  · exact hbot

theorem guarded_cover {F C : Type} (Sat : F → Prop)
    (R : F → C → Prop) (dec : ∀ f c, Decidable (R f c))
    (cover : ∀ f, ¬ Sat f → ∃ c, R f c) (bot f : F)
    (neg : ¬ Sat f) :
    ∃ c, @guard F (R f c) (dec f c) f bot = f := by
  obtain ⟨c,hc⟩ := cover f neg
  exact ⟨c,by simp [guard,hc]⟩

theorem representatives_to_certificate {F I : Type}
    (Sat : F → Prop) (negKey : I → F)
    (sound : ∀ i, ¬ Sat (negKey i))
    (cover : ∀ f, ¬ Sat f → ∃ i, negKey i = f) (f : F) :
    (¬ Sat f) ↔ ∃ i, negKey i = f := by
  constructor
  · exact cover f
  · rintro ⟨i,hi⟩
    rw [← hi]
    exact sound i

theorem status_diagonal (status : Nat → Bool) (i : Nat)
    (selfComplement : status i = !(status i)) : False := by
  cases h : status i <;> simp [h] at selfComplement

#print axioms timeout_positive
#print axioms timeout_cost
#print axioms no_uniform_bound
#print axioms modulus_diagonal
#print axioms guarded_negative
#print axioms guarded_cover
#print axioms representatives_to_certificate
#print axioms status_diagonal
end Cycle1189
