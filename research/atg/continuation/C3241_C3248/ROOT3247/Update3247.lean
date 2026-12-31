import Std
namespace ROOT3247

def coord (a b c : Nat) (i j h : Nat) : Bool :=
  (a == i) && (b == j) && (c == h)

def toggle (T : Nat → Nat → Nat → Bool) (a b c : Nat) (i j h : Nat) : Bool :=
  Bool.xor (T i j h) (coord a b c i j h)

/-- A single actual rank-one coordinate modification never changes another cell. -/
theorem update_off (T : Nat → Nat → Nat → Bool) (a b c i j h : Nat)
    (hne : i ≠ a ∨ j ≠ b ∨ h ≠ c) :
    toggle T a b c i j h = T i j h := by
  rcases hne with hi|hj|hh
  · have hr : a ≠ i := Ne.symm hi
    have hz : (a == i) = false := beq_eq_false_iff_ne.mpr hr
    simp [toggle, coord, hz]
  · have hr : b ≠ j := Ne.symm hj
    have hz : (b == j) = false := beq_eq_false_iff_ne.mpr hr
    simp [toggle, coord, hz]
  · have hr : c ≠ h := Ne.symm hh
    have hz : (c == h) = false := beq_eq_false_iff_ne.mpr hr
    simp [toggle, coord, hz]

theorem update_on (T : Nat → Nat → Nat → Bool) (a b c : Nat) :
    toggle T a b c a b c = !(T a b c) := by
  simp [toggle, coord]

theorem update_twice (T : Nat → Nat → Nat → Bool) (a b c i j h : Nat) :
    toggle (toggle T a b c) a b c i j h = T i j h := by
  unfold toggle
  cases T i j h <;> cases coord a b c i j h <;> rfl

/-- Given the independently proved lower/upper ranks, the exact gap is one. -/
theorem exact_gap (r k : Nat) (hlo : k ≤ r) (hhi : r ≤ k+1) :
    r = k ∨ r = k+1 := by omega

theorem gap_if_not_lower (r k : Nat) (hhi : r ≤ k+1) (hno : ¬r ≤ k) :
    r = k+1 := by omega

/-- Padding by the exact independent marginal count preserves the one-step gap. -/
theorem pad_gap (r k p : Nat) (hlo : k ≤ r) (hhi : r ≤ k+1) :
    r+p = k+p ∨ r+p = k+p+1 := by omega

#print axioms update_off
#print axioms update_on
#print axioms update_twice
#print axioms exact_gap
#print axioms gap_if_not_lower
#print axioms pad_gap
end ROOT3247
