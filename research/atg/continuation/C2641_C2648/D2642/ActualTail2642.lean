import BitArith2642
import Packing2634
namespace D2642

-- Exact historical two-field layout from D2634/D2626. High field
-- bits are governed by the local numeric field index; both duplicated
-- parents yield the same value regardless of which field is queried.
theorem actual_padded_parent_bit (w N K i:Nat)(rs:D2634.Rows)(hw:0<w)
    (H:∀ a∈D2634.flattenRows rs,a<2^w)
    (hj:(i/w)/2<rs.length)(hk:K≤(i/w)/2)
    (tail:∀ j (h:j<rs.length),K≤j→rs[j]=(N+j-1,N+j-1)):
    (D2634.packed w rs).testBit i=(N+(i/w)/2-1).testBit (i%w):=by
  have he:=exact_field_bit (D2634.packed w rs) w i hw
  change (D2634.packed w rs).testBit i=(D2634.wireIndex w (D2634.packed w rs) (i/w)).testBit (i%w) at he
  rw [he]
  let j:Nat:=(i/w)/2
  have hr:=Nat.mod_add_div (i/w) 2
  have hfields:=(D2634.packed_fields w rs H).2 j hj
  have ht:rs[j]=(N+j-1,N+j-1):=tail j hj hk
  rcases Nat.mod_two_eq_zero_or_one (i/w) with h|h
  · have h0:i/w=2*j:=by change i/w%2+2*j=i/w at hr;omega
    rw [h0,hfields.1,ht]
    rw [show 2*j/2=j by omega]
  · have h0:i/w=2*j+1:=by change i/w%2+2*j=i/w at hr;omega
    rw [h0,hfields.2,ht]
    rw [show (2*j+1)/2=j by omega]

theorem actual_padded_high_zero (w i:Nat)(rs:D2634.Rows)
    (H:∀ a∈D2634.flattenRows rs,a<2^w)(hi:w*(2*rs.length)≤i):
    (D2634.packed w rs).testBit i=false:=by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (D2634.packed_fields w rs H).1 (Nat.pow_le_pow_right (by decide) hi)

-- One restoring-division step. Independent bit-vector circuit
-- implements the two branches, with a remainder below the divisor.
def remStep (k r bit:Nat):Nat×Nat:=
  if k≤2*r+bit then (1,2*r+bit-k) else (0,2*r+bit)
theorem restoring_step (k r bit:Nat)(hk:0<k)(hr:r<k)(hb:bit≤1):
    (remStep k r bit).1=(2*r+bit)/k ∧
    (remStep k r bit).2=(2*r+bit)%k ∧
    (remStep k r bit).2<k:=by
  have hlt:2*r+bit<2*k:=by omega
  by_cases h:k≤2*r+bit
  · rw [remStep,if_pos h]
    have he:2*r+bit=(2*r+bit-k)+k*1:=by omega
    have hd:(2*r+bit)/k=1:=by
      rw [he,Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt (by omega)]
    have hm:(2*r+bit)%k=2*r+bit-k:=by
      calc
        (2*r+bit)%k=((2*r+bit-k)+k*1)%k:=congrArg (fun n=>n%k) he
        _=2*r+bit-k:=by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    exact ⟨hd.symm,hm.symm,by omega⟩
  · rw [remStep,if_neg h,Nat.div_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl,rfl,by omega⟩

#print axioms actual_padded_parent_bit
#print axioms actual_padded_high_zero
#print axioms restoring_step
end D2642
