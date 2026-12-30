import Std
namespace D2658

theorem inv_strip (D j q e C inv:Nat)
    (hC:C=(2^j*(q+e))%D) (hi:(inv*2^j)%D=1) :
    (inv*C)%D=(q+e)%D := by
  rw [hC,Nat.mul_mod_mod,←Nat.mul_assoc, Nat.mul_mod (inv*2^j),hi,Nat.one_mul,Nat.mod_mod]

theorem invert_two (D:Nat) (hD:1<D) (hodd:D%2=1) :
    (2*((D+1)/2))%D=1 := by
  have h:2*((D+1)/2)=D+1:=by omega
  rw [h, Nat.add_mod_left, Nat.mod_eq_of_lt hD]

#print axioms inv_strip
#print axioms invert_two
end D2658
