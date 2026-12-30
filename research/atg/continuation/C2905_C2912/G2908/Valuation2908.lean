import Std
namespace ATG.Valuation2908

-- Exact factorization after adding a positive shift that cancels known
-- low radix residue. This is independent of any algorithm for counting.
theorem shifted (N q : Nat) (hq : 0<q) :
    N+(q-N%q)=q*(N/q+1) := by
  have h := Nat.mod_add_div N q
  have hlt := Nat.mod_lt N hq
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem low_digit_test (N q : Nat) (hq : 0<q) :
    (N+(q-N%q))%(q*2)=0 ↔ (N/q)%2=1 := by
  rw [shifted N q hq, Nat.mul_mod_mul_left]
  have h : (N/q)%2 < 2 := Nat.mod_lt _ (by decide)
  have hmod : (N/q+1)%2=((N/q)%2+1)%2 := by
    rw [Nat.add_mod]
  rw [hmod]
  constructor
  · intro h0
    have hz : ((N/q)%2+1)%2=0 := by
      rcases Nat.mul_eq_zero.mp h0 with ho|ho
      · omega
      · exact ho
    omega
  · intro h1
    rw [h1]
    simp

-- At each bit, the new recovered residue is the old residue plus q iff
-- the next quotient bit is one. Proves exact iterative recovery arithmetic.
theorem residue_step (N q : Nat) (hq : 0<q) :
    N%(q*2)=N%q+q*((N/q)%2) := by
  have h : N=q*(N/q)+N%q := by
    have H := Nat.mod_add_div N q
    omega
  have Hrem : N%q<q := Nat.mod_lt N hq
  have h2 : (N/q)%2<2 := Nat.mod_lt _ (by decide)
  have hd := Nat.mod_add_div (N/q) 2
  have hdecomp : N = q*2*(N/q/2)+(N%q+q*((N/q)%2)) := by
    calc
      N = q*(N/q)+N%q := h
      _ = q*((N/q)%2+2*(N/q/2))+N%q := by conv => lhs; rw [← hd]
      _ = _ := by simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have hrem : N%q+q*((N/q)%2)<q*2 := by
    by_cases hz : (N/q)%2=0
    · simp [hz];omega
    · have ho : (N/q)%2=1 := by omega
      simp [ho];omega
  calc
    N%(q*2) = (q*2*(N/q/2)+(N%q+q*((N/q)%2)))%(q*2) := congrArg (fun n => n%(q*2)) hdecomp
    _ = _ := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]

-- Positive tag factor M erases local modular observations whenever M is
-- divisible by local modulus. At all tensor-copy levels the zero remains.
theorem pad_zero (n M p : Nat) (h : M%p=0) : n*M%p=0 := by
  rw [Nat.mul_mod,h,Nat.mul_zero,Nat.zero_mod]

theorem tensor_zero (n M p k : Nat) (h : M%p=0) (hk:0<k) :
    (n*M)^k%p=0 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ,Nat.mul_mod,pad_zero n M p h,Nat.mul_zero,Nat.zero_mod]

#print axioms shifted
#print axioms low_digit_test
#print axioms residue_step
#print axioms pad_zero
#print axioms tensor_zero
end ATG.Valuation2908
