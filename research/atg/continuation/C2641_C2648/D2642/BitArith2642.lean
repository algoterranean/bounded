import Std
namespace D2642

-- A paid carry boundary: all bits before k are one, bit k zero.
-- The representation is y = upper*2^(k+1)+(2^k−1).
theorem successor_toggle (upper k i:Nat):
    (upper*2^(k+1)+(2^k-1)+1).testBit i=
      if i<k+1 then !((upper*2^(k+1)+(2^k-1)).testBit i)
      else (upper*2^(k+1)+(2^k-1)).testBit i:=by
  have hp:0<2^k:=Nat.two_pow_pos _
  have he:upper*2^(k+1)+(2^k-1)+1=2^(k+1)*upper+2^k:=by
    rw [Nat.mul_comm upper];omega
  rw [he,Nat.mul_comm upper]
  have h1:2^k<2^(k+1):=by rw [Nat.pow_succ];omega
  have h2:2^k-1<2^(k+1):=by omega
  rw [Nat.testBit_two_pow_mul_add upper h1,Nat.testBit_two_pow_mul_add upper h2]
  by_cases hi:i<k+1
  · simp only [hi,if_true,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one]
    have hh:(k=i)↔¬i<k:=by omega
    by_cases hk:i<k
    · have hk':k≠i:=by omega
      simp [hk,hk']
    · have hk':k=i:=by omega
      simp [hk,hk']
  · simp [hi]

-- The natural predecessor (nonzero y) is the same involutive
-- interval flip across the borrow boundary.
theorem predecessor_toggle (upper k i:Nat):
    (upper*2^(k+1)+2^k-1).testBit i=
      if i<k+1 then !((upper*2^(k+1)+2^k).testBit i)
      else (upper*2^(k+1)+2^k).testBit i:=by
  have hp:0<2^k:=Nat.two_pow_pos _
  have h:upper*2^(k+1)+2^k-1=upper*2^(k+1)+(2^k-1):=by omega
  rw [h]
  have he:upper*2^(k+1)+(2^k-1)+1=upper*2^(k+1)+2^k:=by omega
  have H:=successor_toggle upper k i
  rw [he] at H
  by_cases hi:i<k+1
  · rw [if_pos hi] at H ⊢
    rw [H];simp
  · rw [if_neg hi] at H ⊢
    exact H.symm

-- Exact literal msp bit-address transport; the address sum is
-- numeric, not an exponentially large truth-table enumeration.
theorem right_shift_address (a s i:Nat):
    (a/2^s).testBit i=a.testBit (i+s):=(Nat.testBit_add a i s).symm

theorem left_shift_address (a s i:Nat):
    (2^s*a).testBit i=if i<s then false else a.testBit (i-s):=by
  have H:=Nat.testBit_two_pow_mul_add a (show 0<2^s from Nat.two_pow_pos _) i
  simpa using H

-- Field selection for the literal historical radix 2^w. Compute
-- only quotient and remainder by field width; no actual circuit-bit
-- table needs to be enumerated as an auxiliary object.
theorem exact_field_bit (c w i:Nat)(hw:0<w):
    c.testBit i=((c/2^(w*(i/w)))%2^w).testBit (i%w):=by
  have hmod:i%w<w:=Nat.mod_lt _ hw
  rw [Nat.testBit_mod_two_pow]
  simp only [hmod,decide_true,Bool.true_and]
  rw [←Nat.testBit_add]
  have h:=Nat.mod_add_div i w
  rw [show i%w+w*(i/w)=i from h]

-- A short add changes its low S bits arbitrarily, while the upper
-- quotient changes by at most one actual carry.
theorem addition_split (hi lo b S:Nat)(hlo:lo<2^S)(hb:b<2^S):
    let sum:=2^S*hi+lo+b
    sum%2^S=(lo+b)%2^S ∧
      sum/2^S=hi+(lo+b)/2^S ∧ (lo+b)/2^S≤1:=by
  dsimp
  have hp:=Nat.two_pow_pos S
  have he:2^S*hi+lo+b=(lo+b)+2^S*hi:=by omega
  rw [he,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hp,Nat.add_comm ((lo+b)/2^S) hi]
  refine ⟨rfl,rfl,?_⟩
  apply Nat.le_of_lt_succ
  exact (Nat.div_lt_iff_lt_mul hp).mpr (by omega)

#print axioms successor_toggle
#print axioms predecessor_toggle
#print axioms right_shift_address
#print axioms left_shift_address
#print axioms exact_field_bit
#print axioms addition_split
end D2642
