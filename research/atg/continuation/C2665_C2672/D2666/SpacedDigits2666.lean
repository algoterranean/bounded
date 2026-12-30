import Std
namespace D2666

def space (B:Nat) : Nat→Nat
  | 0=>0
  | n+1=>1+B*space B n

theorem space_bound (B n:Nat) (hB:1<B) : space B n<B^n := by
  induction n with
  | zero=>simp [space]
  | succ n ih=>
    rw [space,Nat.pow_succ,Nat.mul_comm (B^n) B]
    have h:=Nat.mul_le_mul_left B (show space B n+1≤B^n by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    omega

theorem scale_space_cons (B D j:Nat) :
    D*space B (j+1)=D+B*(D*space B j) := by
  rw [space,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm D B]

theorem scale_space_digit (B D n i:Nat) (hB:0<B) (hD:D<B) (hi:i<n) :
    (D*space B n / B^i)%B=D := by
  induction n generalizing i with
  | zero=>omega
  | succ n ih=>
    rw [scale_space_cons]
    cases i with
    | zero=>simp [Nat.mod_eq_of_lt hD,Nat.add_mul_mod_self_left]
    | succ i=>
      rw [Nat.pow_succ,Nat.mul_comm (B^i) B,←Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hB,Nat.div_eq_of_lt hD,Nat.zero_add]
      exact ih i (by omega)

-- Every scaled radix digit lies in lower half and is odd.
-- This yields a run start at each separate base-B block.
theorem isolated_digits (N D G i:Nat) (hN:0<N) (hD:D<2^(N-1))
    (hodd:D%2=1) (hi:i<G) :
    let d:=(D*space (2^N) G / (2^N)^i)%(2^N)
    d%2=1 ∧ d<2^(N-1) := by
  have hpow:2^(N-1)<2^N:=by
    calc
      2^(N-1) < 2^(N-1+1) := by
        rw [Nat.pow_succ]
        have := Nat.two_pow_pos (N-1)
        omega
      _ = 2^N := by congr 1; omega
  dsimp
  rw [scale_space_digit (2^N) D G i (Nat.two_pow_pos _) (Nat.lt_trans hD hpow) hi]
  exact ⟨hodd,hD⟩

theorem scale_space_bit (N D G i j:Nat) (hD:D<2^N) (hi:i<G) (hj:j<N) :
    (D*space (2^N) G).testBit (N*i+j)=D.testBit j := by
  have hd:=scale_space_digit (2^N) D G i (Nat.two_pow_pos _) hD hi
  have h:=congrArg (fun x:Nat=>x.testBit j) hd
  change ((D*space (2^N) G / (2^N)^i)%2^N).testBit j = D.testBit j at h
  rw [←Nat.pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow] at h
  rw [decide_eq_true hj,Bool.true_and,Nat.add_comm] at h
  exact h

theorem actual_run_starts (N D G i:Nat) (hN:0<N) (hD:D<2^(N-1))
    (hodd:D%2=1) (hi:i+1<G) :
    (D*space (2^N) G).testBit (N*(i+1)-1)=false ∧
    (D*space (2^N) G).testBit (N*(i+1))=true := by
  have hp:2^(N-1)<2^N:=Nat.pow_lt_pow_right (by decide) (by omega)
  have hb:=Nat.lt_trans hD hp
  have h:=scale_space_bit N D G i (N-1) hb (by omega) (by omega)
  have hh:=scale_space_bit N D G (i+1) 0 hb hi hN
  rw [Nat.testBit_lt_two_pow hD] at h
  rw [Nat.testBit_zero,hodd,Nat.add_zero] at hh
  rw [show N*(i+1)-1=N*i+(N-1) by rw [Nat.mul_succ];omega]
  exact ⟨h,hh⟩

theorem space_address (N G j:Nat) (hN:0<N) (hj:j<N*G) :
    (space (2^N) G).testBit j=decide (j%N=0) := by
  have hi:j/N<G := (Nat.div_lt_iff_lt_mul hN).2 (by rw [Nat.mul_comm];exact hj)
  have h:=scale_space_bit N 1 G (j/N) (j%N)
    (Nat.pow_lt_pow_right (by decide:1<2) hN) hi (Nat.mod_lt _ hN)
  rw [Nat.one_mul,show N*(j/N)+j%N=j by rw [Nat.add_comm];exact Nat.mod_add_div _ _] at h
  rw [h,show (1:Nat)=2^0 by decide,Nat.testBit_two_pow]
  by_cases hz:j%N=0 <;> simp [hz,eq_comm]

theorem repeat_address (N G j v:Nat) (hN:0<N) (hj:j<N*G) (hv:v<2^N) :
    (v*space (2^N) G).testBit j=v.testBit (j%N) := by
  have hi:j/N<G := (Nat.div_lt_iff_lt_mul hN).2 (by rw [Nat.mul_comm];exact hj)
  have h:=scale_space_bit N v G (j/N) (j%N) hv hi (Nat.mod_lt _ hN)
  rw [show N*(j/N)+j%N=j by rw [Nat.add_comm];exact Nat.mod_add_div _ _] at h
  exact h

theorem scale_space_bound (B G v:Nat) (hB:0<B) (hv:v<B) :
    v*space B G<B^G := by
  induction G with
  | zero=>simp [space]
  | succ j ih=>
    rw [scale_space_cons,Nat.pow_succ,Nat.mul_comm (B^j) B]
    have h:=Nat.mul_le_mul_left B (show v*space B j+1≤B^j by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    omega

#print axioms repeat_address
#print axioms scale_space_bound
#print axioms space_address
#print axioms scale_space_bit
#print axioms actual_run_starts
#print axioms space_bound
#print axioms scale_space_cons
#print axioms scale_space_digit
#print axioms isolated_digits
end D2666
