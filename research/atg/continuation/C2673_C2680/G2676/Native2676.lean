import Descriptor2676
import Blocks2676
namespace ATG.G2676
open ATG.BinaryPVFormation ATG.BinaryPVCut
noncomputable section

/-- Actual formed source primitive nest on a hidden long word and a
concretely supplied base (e.g. the actual padded reply selected by a
short descriptor). The final msp shift is the FULL hidden z. -/
def nativeMultiplier (base z:Nat) : Nat :=
  evalCode .msp ![evalCode .add ![
    evalCode .mul ![base,evalCode .smash ![z,1]],
    evalCode .len (fun _=>z)],z]

theorem nativeMultiplier_eq (base z:Nat) :
    nativeMultiplier base z=(base*2^z.size+z.size)/2^z := by
  simp [nativeMultiplier,evalCode,msp,smash,Nat.size_one]

theorem dependent_descriptor (base z v w:Nat)
    (hb:base<2^v) (hz:z<2^w) :
    ∃ ell≤w,∃ s≤v+w+2,
      ell=z.size ∧ s=min (v+w+2) z ∧
      nativeMultiplier base z=(base*2^ell+ell)/2^s := by
  have he:z.size≤w:=Nat.size_le.mpr hz
  have hpow:2^z.size<2^(w+1):=Nat.pow_lt_pow_right (by decide) (by omega)
  have hm:=mul_width base (2^z.size) v (w+1) hb hpow
  have hs:z.size<2^(v+(w+1)):=by
    have h : z.size < 2^z.size := Nat.lt_two_pow_self
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hbound:=add_width _ _ (v+(w+1)) (v+(w+1)) hm hs
  rw [Nat.max_self,show v+(w+1)+1=v+w+2 by omega] at hbound
  refine ⟨z.size,he,min (v+w+2) z,Nat.min_le_left _ _,rfl,rfl,?_⟩
  rw [nativeMultiplier_eq]
  exact exact_capped_shift _ (v+w+2) z hbound

theorem actual_dense_outer (m a:Nat) (ha:a<2^m) (bs:List Bool)
    (i j:Nat) (hi:i<m) (hj:j<bs.length) :
    (evalCode .mul ![a,spaced (2^m) bs]).testBit (i+m*j)=
      (a.testBit i && bs[j]) := exact_outer_bit m a ha bs i j hi hj

#print axioms nativeMultiplier_eq
#print axioms dependent_descriptor
#print axioms actual_dense_outer
end
end ATG.G2676
