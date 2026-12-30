import Std
namespace D2778
-- The actual finite Herbrand dependency DAG has a fixed number of stages.
-- A new stage's algorithm (including any earlier honest teacher reply)
-- is bounded by one ordinary power of its prior envelope.
def env (d c : Nat) : Nat → Nat
  | 0 => d+2
  | k+1 => (env d c k)^c

theorem env_closed (d c k : Nat) :
    env d c k = (d+2)^(c^k) := by
  induction k with
  | zero => simp [env]
  | succ k ih => rw [env,ih,←Nat.pow_mul,Nat.pow_succ]

theorem dag_poly_bound (d c : Nat) (R : Nat→Nat)
    (h0 : R 0 ≤ d+2) (hs : ∀ k, R (k+1) ≤ (R k)^c) :
    ∀ k, R k ≤ (d+2)^(c^k) := by
  intro k; rw [←env_closed]
  induction k with
  | zero => exact h0
  | succ k ih =>
    exact Nat.le_trans (hs k) (Nat.pow_le_pow_left ih c)

-- One fixed binary d description can pay for the candidate-generating
-- subprogram's prior-history reconstruction. K is a fixed program overhead.
theorem advice_program_paid (d K j t : Nat)
    (hd : d≥1) (hlen : 2^j≤d) (ht : t≤d^K) :
    2^j*(t+1) ≤ (d+2)^(K+2) := by
  calc
    2^j*(t+1) ≤ d*(d^K+1) := Nat.mul_le_mul hlen (Nat.add_le_add_right ht 1)
    _ ≤ (d+2)^1 * (d+2)^(K+1) := by
      apply Nat.mul_le_mul
      · simp
      · rw [Nat.pow_succ]
        have h : d^K≤(d+2)^K := Nat.pow_le_pow_left (by omega) _
        have hpos : 1≤(d+2)^K := Nat.one_le_pow _ _ (by omega)
        calc
          d^K+1 ≤ (d+2)^K+(d+2)^K := Nat.add_le_add h hpos
          _ = (d+2)^K*2 := by omega
          _ ≤ (d+2)^K*(d+2) := Nat.mul_le_mul_left _ (by omega)
    _ = (d+2)^(K+2) := by rw [←Nat.pow_add]; congr 1; omega

-- Fixed success elapsed budget, no full padded trace required.
theorem short_cap_paid (n d τ : Nat) (h : τ≤2^d) :
    τ ≤ (n+2)^d :=
  Nat.le_trans h (Nat.pow_le_pow_left (by omega) d)

theorem witness_matrix_refuted (Good Success : Prop)
    (h : Good → Success) : ¬(Good ∧ ¬Success) := by
  intro win;exact win.2 (h win.1)

#print axioms env_closed
#print axioms dag_poly_bound
#print axioms advice_program_paid
#print axioms short_cap_paid
#print axioms witness_matrix_refuted
end D2778
