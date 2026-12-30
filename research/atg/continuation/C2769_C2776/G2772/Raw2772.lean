import Packing2634
namespace ATG.G2772.Raw
open D2634

theorem field_bit (c w j:Nat)(hw:0<w):
    (wireIndex w c (j/w)).testBit (j%w)=c.testBit j:=by
  unfold wireIndex
  rw [Nat.testBit_mod_two_pow,show decide (j%w<w)=true from decide_eq_true (Nat.mod_lt _ hw),Bool.true_and]
  rw [←Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]
  have h:=Nat.mod_add_div j w
  congr 1;omega

theorem low_prefix (c P j:Nat)(h:j<P):(c%2^P).testBit j=c.testBit j:=by
  rw [Nat.testBit_mod_two_pow,show decide (j<P)=true from decide_eq_true h,Bool.true_and]

theorem tail_exact (N w h j:Nat)(rs:Rows)(hw:0<w)
    (H:∀ a∈flattenRows rs,a<2^w)
    (tail:∀ i (hi:i<rs.length),h≤i→rs[i]=(N+i-1,N+i-1))
    (hj:2*w*h≤j)(hj':j<2*w*rs.length):
    (packed w rs).testBit j=(N+(j/w)/2-1).testBit (j%w):=by
  let q:=j/w;let i:=q/2
  have hq:q<2*rs.length:=by
    apply Nat.div_lt_of_lt_mul
    rw [show w*(2*rs.length)=2*w*rs.length by ac_rfl];exact hj'
  have hlow:2*h≤q:=by
    apply (Nat.le_div_iff_mul_le hw).2
    rwa [show 2*h*w=2*w*h by ac_rfl]
  have hi:i<rs.length:=by dsimp [i];omega
  have hi':h≤i:=by dsimp [i];omega
  have ht:=tail i hi hi'
  obtain ⟨h0,h1⟩:=(packed_fields w rs H).2 i hi
  rw [ht] at h0 h1
  have hm:wireIndex w (packed w rs) q=N+i-1:=by
    have hh:q=2*i∨q=2*i+1:=by dsimp [i];omega
    rcases hh with hh|hh <;> rw [hh] <;> assumption
  rw [←field_bit (packed w rs) w j hw]
  change (wireIndex w (packed w rs) q).testBit (j%w)=(N+i-1).testBit (j%w)
  rw [hm]

#print axioms field_bit
#print axioms low_prefix
#print axioms tail_exact
end ATG.G2772.Raw
