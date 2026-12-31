import Std
namespace Root3327
/-- Raised logarithmic envelope: composition raises a fixed exponent,
    and stays far below exponential in the unary degree parameter. -/
theorem compose_exponent (l u a b : Nat) (hl : 2 ≤ l) (ha : 1 ≤ a)
    (hu : u ≤ l^a) :
    (u+2)^b ≤ l^((a+1)*b) := by
  have hbase : l ≤ l^a := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0<l) ha
  have hs : u+2 ≤ 2*(l^a) := by omega
  have hright : 2*(l^a) ≤ l^(a+1) := by
    rw [Nat.pow_succ]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right (l^a) hl
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_trans hs hright) _

/-- An explicit product bound for enumerating all smaller unary inputs. -/
theorem enumerate_envelope (d l a t : Nat) (hd : d+1≤2^l)
    (ht : t≤2^(l^a)) (hl:2≤l) (ha:1≤a) :
    (d+1)*t ≤ 2^(l^(a+1)) := by
  have hb : l ≤ l^a := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0<l) ha
  have h1 : l^a+l ≤ 2*l^a := by omega
  have h2 : 2*l^a ≤ l^(a+1) := by
    rw [Nat.pow_succ]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right (l^a) hl
  have h3 : (d+1)*t ≤ 2^l*2^(l^a) := Nat.mul_le_mul hd ht
  rw [← Nat.pow_add] at h3
  exact Nat.le_trans h3 (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_trans (by omega : l+l^a≤2*l^a) h2))

/-- Polynomial physical overhead remains an explicit exponential
    envelope in a polynomial of the logarithmic parameter. -/
theorem physical_overhead (l a b n t : Nat) (hl:2≤l) (ha:1≤a)
    (hn:n+1≤2^(l^a)) (ht:t+1≤2^(l^a)) :
    (n+t+2)^b ≤ 2^(l^(a+b+2)) := by
  have hsum : n+t+2 ≤ 2*2^(l^a) := by omega
  have hbase : 2*2^(l^a) ≤ 2^(l^(a+1)) := by
    rw [Nat.mul_comm,← Nat.pow_succ]
    apply Nat.pow_le_pow_right (by decide : 0<2)
    have h1 : l ≤ l^a := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0<l) ha
    have h2 : l^a+1 ≤ 2*l^a := by omega
    have h3 : 2*l^a≤l^(a+1) := by
      rw [Nat.pow_succ]
      simpa [Nat.mul_comm] using Nat.mul_le_mul_right (l^a) hl
    exact Nat.le_trans h2 h3
  have hp := Nat.pow_le_pow_left (Nat.le_trans hsum hbase) b
  rw [← Nat.pow_mul] at hp
  have small : ∀ j : Nat, j ≤ l^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ]
      cases j with
      | zero => simp; omega
      | succ j =>
        have hmul : (j+1)*2 ≤ l^(j+1)*l := Nat.mul_le_mul ih hl
        omega
  have hmul : l^(a+1)*b ≤ l^(a+1)*l^b := Nat.mul_le_mul_left _ (small b)
  rw [← Nat.pow_add] at hmul
  have hpow : l^(a+1+b) ≤ l^(a+b+2) := Nat.pow_le_pow_right (by omega : 0<l) (by omega)
  have hc := Nat.le_trans hmul hpow
  exact Nat.le_trans hp (Nat.pow_le_pow_right (by decide : 0<2) hc)

/-- Once the exponent of the physical-time envelope is smaller than the
    actual unbounded degree, even the tiniest raw input's cap suffices. -/
theorem timely_of_subdegree (n d exponent elapsed : Nat)
    (ht : elapsed ≤ 2^exponent) (he : exponent≤d) :
    elapsed ≤ (n+2)^d := by
  exact Nat.le_trans ht (Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0<2) he)
    (Nat.pow_le_pow_left (by omega : 2≤n+2) d))

/-- Actual finite disjunction refutation with adaptive reply functions.
    This is only the local logical kernel; Herbrand witness extraction
    belongs to universal first-order theory, not PA. -/
def replies {P Z:Type} (p:P) (term:Nat→P→List Z→Z) : Nat→List Z
| 0 => []
| n+1 => replies p term n ++ [term n p (replies p term n)]
theorem roster_no_win {P Z:Type} (p:P) (reply:Nat→P→List Z→Z)
    (success:Nat→P→List Z→Z→Prop)
    (k:Nat) (fail:∀ i, i<k → ¬success i p (replies p reply i) (reply i p (replies p reply i))) :
    ¬ ∃ i, i<k ∧ success i p (replies p reply i) (reply i p (replies p reply i)) := by
  rintro ⟨i,hi,h⟩
  exact fail i hi h

#print axioms compose_exponent
#print axioms enumerate_envelope
#print axioms physical_overhead
#print axioms timely_of_subdegree
#print axioms roster_no_win
end Root3327
