import Std
namespace G2380
def cap (t a : Nat) := min t a
theorem cap_step (b t a : Nat) (hb : 1 ≤ b) :
    cap t (b * cap t a) = cap t (b*a) := by
  unfold cap
  by_cases h : a ≤ t
  · rw [Nat.min_eq_right h]
  · have ht : t ≤ a := by omega
    rw [Nat.min_eq_left ht]
    have hbt : t ≤ b*t := by
      calc
        t = 1*t := by simp
        _ ≤ b*t := Nat.mul_le_mul_right t hb
    have hba : t ≤ b*a := Nat.le_trans hbt (Nat.mul_le_mul_left b ht)
    simp [Nat.min_eq_left hbt, Nat.min_eq_left hba]
theorem unsat_step (b t x y : Nat)
    (h : y = cap t (b*x)) (hy : y < t) : y = b*x := by
  unfold cap at h
  by_cases hle : b*x ≤ t
  · simpa [Nat.min_eq_right hle] using h
  · have hlt : t ≤ b*x := by omega
    rw [Nat.min_eq_left hlt] at h
    omega
theorem block_step (b t P a a' k : Nat) (hb : 1 ≤ b)
    (h : a' = b*a) :
    cap t (b * cap t (P^k*a)) = cap t (P^k*a') := by
  rw [cap_step b t _ hb,h]
  rw [Nat.mul_left_comm b (P^k) a]
theorem block_boundary (b t P a k : Nat) (hb : 1 ≤ b)
    (h : b*a=P) :
    cap t (b * cap t (P^k*a)) = cap t (P^(k+1)) := by
  rw [cap_step b t _ hb,Nat.mul_left_comm b (P^k) a,h,Nat.pow_succ]
theorem cap_constant (b t : Nat) (hb : 1 ≤ b) :
    cap t (b*t)=t := by
  apply Nat.min_eq_left
  calc
    t = 1*t := by simp
    _ ≤ b*t := Nat.mul_le_mul_right t hb
def iter (b t x : Nat) : Nat → Nat
  | 0 => cap t x
  | h+1 => cap t (b*(iter b t x h))
theorem stride (b t x h : Nat) (hb : 1≤b) :
    iter b t x h = cap t (b^h*x) := by
  induction h with
  | zero => simp [iter]
  | succ h ih =>
    rw [iter,ih,cap_step b t _ hb,Nat.pow_succ]
    rw [Nat.mul_comm (b^h) b,Nat.mul_assoc]
theorem same_degree_anchor {A : Type} (B : A → Nat → Prop)
    (unique : ∀ w d e, B w d → B w e → d=e)
    (w : A) (d e : Nat) (hd : B w d) (he : B w e) : e=d :=
  (unique w d e hd he).symm
#print axioms cap_step
#print axioms unsat_step
#print axioms block_step
#print axioms block_boundary
#print axioms cap_constant
#print axioms stride
#print axioms same_degree_anchor
end G2380
