import Std
namespace ATG.Probability2954

-- Suppose g=b-a is the guaranteed number of missing values, and
-- a≤2*l*g is the small relative gap convention. M is raw draw space.
theorem small_gap_trials (a g M L : Nat) (hL : 1≤L)
    (hgap : a≤2*L*g) (hM : M≤2*(a+g)) :
    M≤8*L*g := by
  have h1 : g≤L*g := by
    have h := Nat.mul_le_mul_right g hL
    simpa using h
  have h2 : 2*L*g=2*(L*g) := by rw [Nat.mul_assoc]
  have h8 : 8*L*g=8*(L*g) := by rw [Nat.mul_assoc]
  rw [h2] at hgap
  rw [h8]
  omega

-- A simplified finite version of uniform substantiality extension.
-- For each old E-state at least half of equal-size fresh sample
-- space is good. Exponent increase 1 is independent of precision.
theorem exponent_shift (n c A e M G : Nat) (hn : 2≤n)
    (hOld : A≤e*n^c) (hJoint : e*M≤2*G) :
    A*M≤G*n^(c+1) := by
  have h1 := Nat.mul_le_mul_right M hOld
  have h2 := Nat.mul_le_mul_right (n^c) hJoint
  have h3 := Nat.mul_le_mul_right (G*n^c) hn
  calc
    A*M ≤ e*n^c*M := h1
    _ = (e*M)*n^c := by rw [Nat.mul_right_comm e]
    _ ≤ (2*G)*n^c := h2
    _ = 2*(G*n^c) := by rw [Nat.mul_assoc]
    _ ≤ n*(G*n^c) := h3
    _ = G*n^(c+1) := by rw [Nat.pow_succ,Nat.mul_comm n (G*n^c),Nat.mul_assoc]

-- Each independent draw has M total values, and A bad values. If
-- t*G ≥ M with M=A+G then (A+G)^t≥2*A^t for t≥1.
theorem bernoulli_lower (A G t : Nat) :
    A^(t+1)+(t+1)*G*A^t ≤ (A+G)^(t+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := Nat.mul_le_mul_right (A+G) ih
    rw [←Nat.pow_succ] at h
    -- Expansion with one nonnegative extra term.
    calc
      A^(t+1+1)+(t+1+1)*G*A^(t+1)
        ≤ A^(t+1+1)+(t+1+1)*G*A^(t+1)+((t+1)*G*A^t)*G := Nat.le_add_right _ _
      _ = (A^(t+1)+(t+1)*G*A^t)*(A+G) := by
        simp only [Nat.pow_succ,Nat.add_mul,Nat.mul_add,Nat.one_mul]
        simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        omega
      _ ≤ (A+G)^(t+1+1) := h

theorem repeated_miss_half (A G t : Nat) (ht : 1≤t) (h : A+G≤t*G) :
    2*A^t ≤ (A+G)^t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  have hh := bernoulli_lower A G k
  change A+G≤(k+1)*G at h
  have hA : A≤(k+1)*G := by omega
  have hm := Nat.mul_le_mul_right (A^k) hA
  rw [Nat.mul_comm A (A^k),←Nat.pow_succ] at hm
  change A^(k+1) ≤ (k+1)*G*A^k at hm
  change 2*A^(k+1) ≤ (A+G)^(k+1)
  omega

-- Ambient miss ensures checker cannot mark; exact represented witness
-- mask makes first valid unmarked slot a genuine dWPHP witness in hull.
theorem unmarked_missing (Hit : α → β → Prop) (Valid Marked : α → Prop)
    (mask : ∀ i, Marked i ↔ ∃ x, Hit i x) (i : α)
    (hi : Valid i) (hu : ¬Marked i) :
    ∃ j, Valid j ∧ ∀ x, ¬Hit j x := by
  exact ⟨i,hi,fun x h => hu ((mask i).mpr ⟨x,h⟩)⟩

-- A single bad random word among 2^L permits exact zero approximate
-- answer at precision Delta if 2^L≥Delta. This is the obstruction to
-- verifying arbitrary Π₁ predicates with polynomial unary precision.
theorem rare_zero_allowed (Delta L : Nat) (h : Delta≤2^L) :
    Delta*1≤2^L := by simpa using h

#print axioms small_gap_trials
#print axioms exponent_shift
#print axioms bernoulli_lower
#print axioms repeated_miss_half
#print axioms unmarked_missing
#print axioms rare_zero_allowed
end ATG.Probability2954
