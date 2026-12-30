import CarryExist2642
import BitArith2642
import BinaryPVFormation
namespace D2642
open ATG.BinaryPVCut ATG.BinaryPVFormation
noncomputable section

-- These are actual historical Code constructors, not a surrogate
-- arithmetic language. The previous lemma verifies the corresponding
-- truth-table bit transformation on each eligible carry interval.
theorem native_succ_address (upper k i:Nat):
    (evalCode .succ (fun _=>upper*2^(k+1)+(2^k-1))).testBit i=
      if i<k+1 then !((upper*2^(k+1)+(2^k-1)).testBit i)
      else (upper*2^(k+1)+(2^k-1)).testBit i:=successor_toggle upper k i

theorem native_msp_address (a s i:Nat):
    (evalCode .msp ![a,s]).testBit i=a.testBit (i+s):=right_shift_address a s i

theorem native_mul_pow_address (a s i:Nat):
    (evalCode .mul ![2^s,a]).testBit i=if i<s then false else a.testBit (i-s):=
  left_shift_address a s i

theorem native_smash_address (a b i:Nat):
    (evalCode .smash ![a,b]).testBit i=decide (a.size*b.size=i):=by
  change (2^(a.size*b.size)).testBit i=_
  rw [Nat.testBit_two_pow]

theorem native_len_short (a ell:Nat)(h:a<2^(2^ell)):
    (evalCode .len (fun _=>a)).size≤ell+1:=by
  change a.size.size≤ell+1
  have ha:a.size≤2^ell:=Nat.size_le.mpr h
  have hb:2^ell<2^(ell+1):=by rw [pow_succ];have := Nat.two_pow_pos ell;omega
  exact Nat.size_le.mpr (ha.trans_lt hb)

theorem native_add_split (hi lo b S:Nat)(hlo:lo<2^S)(hb:b<2^S):
    let sum:=evalCode .add ![2^S*hi+lo,b]
    sum%2^S=(lo+b)%2^S ∧
      sum/2^S=hi+(lo+b)/2^S ∧ (lo+b)/2^S≤1:=addition_split hi lo b S hlo hb

theorem native_eligible_succ (y M:Nat)(h:evalCode .succ (fun _=>y)<2^M):
    ∃ k<M,∀ i,(evalCode .succ (fun _=>y)).testBit i=
      if i<k+1 then !(y.testBit i) else y.testBit i:=
  eligible_successor_interval y M h

#print axioms native_eligible_succ
#print axioms native_succ_address
#print axioms native_msp_address
#print axioms native_mul_pow_address
#print axioms native_smash_address
#print axioms native_len_short
#print axioms native_add_split
end
end D2642
