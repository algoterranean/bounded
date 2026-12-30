import Std
namespace ATG.Addr3146

-- The actual serializer has gate header H then four equal row spans.
-- A source that computes the normal sign address can bypass the decoder.
theorem raw_sign_split (base hdr rowLen row within : Nat)
    (hL : 0<rowLen) (hW : within<rowLen) :
    (base+hdr+row*rowLen+within-base-hdr)/rowLen=row ∧
    (base+hdr+row*rowLen+within-base-hdr)%rowLen=within := by
  have hh : base+hdr+row*rowLen+within-base-hdr=row*rowLen+within := by omega
  rw [hh]
  constructor
  · rw [Nat.mul_comm row rowLen,Nat.mul_add_div hL]
    rw [Nat.div_eq_of_lt hW,Nat.add_zero]
  · rw [Nat.mul_comm row rowLen,Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hW

theorem trace_address_split (header rowLen t col : Nat)
    (hL : 0<rowLen) (hC : col<rowLen) :
    (header+t*rowLen+col-header)/rowLen=t ∧
    (header+t*rowLen+col-header)%rowLen=col := by
  simpa using raw_sign_split header 0 rowLen t col hL hC

-- A nonconstant affine coordinate run is injective in its relative index.
theorem affine_run_eq (x d u v : Int) (hd : d≠0) :
    x+d*u=x+d*v ↔ u=v := by
  constructor
  · intro h
    have hh : d*u=d*v := by omega
    exact Int.eq_of_mul_eq_mul_left hd hh
  · intro h; rw [h]

-- Exact path-local false comparison can be preserved by just one differing
-- address bit, rather than preserving the global equality function.
theorem differing_coordinate {ι : Type} {a b : ι→Bool}
    (i : ι) (h : a i≠b i) : a≠b := by
  intro e
  exact h (congrFun e i)

theorem one_bit_witness {ι X : Type} (a b : X→ι→Bool)
    (x₀ x : X) (i : ι) (h : a x₀ i≠b x₀ i)
    (eq : Bool.xor (a x i) (b x i)=Bool.xor (a x₀ i) (b x₀ i)) :
    a x≠b x := by
  apply differing_coordinate i
  cases ha : a x₀ i <;> cases hb : b x₀ i <;>
    cases hc : a x i <;> cases hd : b x i <;> simp_all

#print axioms raw_sign_split
#print axioms trace_address_split
#print axioms affine_run_eq
#print axioms differing_coordinate
#print axioms one_bit_witness
end ATG.Addr3146
