import Std
namespace R3645

def lower (B a : Nat) : Nat := 2^((B+2)^a)
def upper (B : Nat) : Nat := 2^(2^(B/2))
def gap (B : Nat) : Nat := 2^(2^B)

theorem interval_robust (B a r : Nat) (h : (B+2)^a*r≤2^(B/2)) :
    (lower B a)^r≤upper B := by
  unfold lower upper
  rw [←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) h

theorem interval_anchors_safe (B m k : Nat) (hm : m≤upper B)
    (h : 2^(B/2)*k<2^B) : m^k<gap B := by
  unfold upper at hm
  unfold gap
  apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hm k)
  rw [←Nat.pow_mul]
  exact Nat.pow_lt_pow_right (by decide) h

theorem aligned_anchor_safe (G : Nat → Bool) (B d j k n : Nat)
    (hgap : ∀ m, B<m → m≤d^j → G m=false)
    (hd : 1≤d) (hkj : k≤j) (hn : n≤d^k) (ha : G n=true) : n≤B := by
  apply Nat.le_of_not_gt
  intro hb
  have hh:=hgap n hb (Nat.le_trans hn (Nat.pow_le_pow_right hd hkj))
  rw [hh] at ha
  contradiction

theorem aligned_early_cost (B d a k : Nat) (h : lower B a≤d) :
    (2^((B+2)^a))^k≤d^k := by
  exact Nat.pow_le_pow_left h k

end R3645
#print axioms R3645.interval_robust
#print axioms R3645.interval_anchors_safe
#print axioms R3645.aligned_anchor_safe
#print axioms R3645.aligned_early_cost
