import Std
namespace ATG.InternalDegree2930
def clippedPower (b L : Nat) : Nat → Nat
  | 0 => min L 1
  | d+1 => min L (b * clippedPower b L d)

theorem clip_step (b L x : Nat) (hb : 1≤b) :
    min L (b * min L x) = min L (b*x) := by
  by_cases h : x≤L
  · simp [Nat.min_eq_right h]
  · have h' : L≤x := by omega
    rw [Nat.min_eq_left h']
    have h1 := Nat.mul_le_mul_right L hb
    have h2 := Nat.mul_le_mul_left b h'
    simp at h1
    have h3 : L≤b*x := by omega
    rw [Nat.min_eq_left h1,Nat.min_eq_left h3]

theorem clipped_exact (b L d : Nat) (hb : 1≤b) :
    clippedPower b L d = min L (b^d) := by
  induction d with
  | zero => simp [clippedPower]
  | succ d ih =>
    rw [clippedPower,ih,clip_step b L (b^d) hb,Nat.pow_succ,Nat.mul_comm b (b^d)]

theorem capped_accept (b L d : Nat) (hb : 1≤b) :
    clippedPower b L d = L ↔ L≤b^d := by
  rw [clipped_exact b L d hb]
  constructor
  · intro h
    have h0 := Nat.min_le_right L (b^d)
    omega
  · intro h
    exact Nat.min_eq_left h

-- An explicit sufficient bitlength branch: if L < 2^bits and bits≤d,
-- no repeated multiplication is needed. The physical input exponent
-- can be huge (unary d); the comparison is on represented L.
theorem immediate_branch (b L d bits : Nat) (hb : 2≤b) (hL : L<2^bits)
    (hd : bits≤d) : L≤b^d := by
  have h1 : 2^bits≤2^d := Nat.pow_le_pow_right (by decide) hd
  have h2 : 2^d≤b^d := Nat.pow_le_pow_left hb d
  omega

-- Finite approximation of common defeating query from nested caps.
-- Each larger cap's defeating query defeats all previous cutoffs.
theorem defeats_prefix (Bad : Nat → α → Prop)
    (mono : ∀ k l x, k≤l → Bad l x → Bad k x)
    (all : ∀ k, ∃ x, Bad k x) :
    ∀ k, ∃ x, ∀ l≤k, Bad l x := by
  intro k; obtain ⟨x,h⟩ := all k
  exact ⟨x,fun l hl => mono l k x hl h⟩

#print axioms clip_step
#print axioms clipped_exact
#print axioms capped_accept
#print axioms immediate_branch
#print axioms defeats_prefix
end ATG.InternalDegree2930
