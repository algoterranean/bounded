import PaperIVLocalAllRoots1080

namespace ATG.PaperIVLocal1080
open ATG.PaperIVLocal1079 ATG.FiveBoundedRecord ATG.FivePowerQuotient Polynomial
open ATG.BinaryPVFOL ATG.BinaryPVCompositional ATG.BinaryPVConcreteBridge ATG.BinaryPVCut
open ATG.CanonicalStrings ATG.NonstandardStrings
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable section

theorem trim_coefficient {n d : Nat} {W : List Bool} (h : Full n d W)
    {t i j k : Nat} (ht:t≤3) (hi:i≤n+1) (hj:j≤d+d) (hk:k≤d+d+1) :
    (readCell (trim W) t i j k : F5) = (readCell W t i j k : F5) := by
  have hf : Full n d (trim W) := by simpa [Full,Cell,trim_bit] using h
  have hs := read_spec h ht hi hj hk
  have hm : Cell W t i j k (readCell W t i j k) := (hs.2 _ hs.1).mpr rfl
  have hmt : Cell (trim W) t i j k (readCell W t i j k) :=
    by simpa [Cell,trim_bit] using hm
  exact mark_value hf ht hi hj hk hs.1 hmt

theorem trim_flatModulus {n d : Nat} {W : List Bool} (h : Full n d W) :
    flatModulus d (trim W)=flatModulus d W := by
  ext j
  unfold flatModulus
  rw [coeff_polyOf,coeff_polyOf]
  by_cases hj : j≤d
  · rw [if_pos hj,if_pos hj]
    exact trim_coefficient h (by omega : 2≤3) (by omega : 0≤n+1) (by omega : j≤d+d) (by omega : 0≤d+d+1)
  · rw [if_neg hj,if_neg hj]

theorem trim_flatU {n d : Nat} {W : List Bool} (h : Full n d W) {i : Nat} (hi : i≤n+1) :
    flatU d (trim W) i=flatU d W i := by
  ext j
  unfold flatU
  rw [coeff_polyOf,coeff_polyOf]
  by_cases hj : j≤d
  · rw [if_pos hj,if_pos hj]
    exact trim_coefficient h (by omega : 0≤3) hi (by omega : j≤d+d) (by omega : 0≤d+d+1)
  · rw [if_neg hj,if_neg hj]

/-- The actual standard binary PV field-check body is complete for every
root in any supplied genuine monic irreducible quotient. The modulus and
initial root are exactly preserved through canonical bit normalization;
no field enlargement, different root, or hidden witness is introduced. -/
theorem every_root_binary_field_iff (N : Nat) {f : F5[X]} (hf : f.Monic)
    (hi : Irreducible f) (r : AdjoinRoot f) :
    r^(2^(N.size+1))=2 ↔ ∃ D W P : Nat, D.size=f.natDegree ∧
      Holds standardStructure ![W,P,D,N] FieldBody ∧
      flatModulus D.size W.bits=f ∧
      AdjoinRoot.mk f (flatU D.size W.bits 0)=r := by
  constructor
  · intro hr
    let n := N.size
    let d := f.natDegree
    obtain ⟨X,Y,hg,hm,hu,_⟩ := (every_genuine_root_field_certificate hf hi n r).mp hr
    let W := decodeBits (trim X)
    let P := decodeBits (trim Y)
    have hW : W.bits=trim X := decode_canon_bits _ (trim_canon _)
    have hP : P.bits=trim Y := decode_canon_bits _ (trim_canon _)
    obtain ⟨D,hD⟩ := stdSize_onto d
    have hm' : flatModulus D.size W.bits=f := by rw [hD,hW,trim_flatModulus hg.1,hm]
    have hu' : AdjoinRoot.mk f (flatU D.size W.bits 0)=r := by
      rw [hD,hW,trim_flatU hg.1 (by omega : 0≤n+1),hu]
    refine ⟨D,W,P,hD,(field_body_standard N D W P).mpr ⟨?_,?_⟩,hm',hu'⟩
    · rw [hD,hW,hP]
      exact (geo_trim _ _ _ _).mpr hg
    · rw [hm']
      exact hi
  · rintro ⟨D,W,P,hD,hcheck,hm,hu⟩
    have hg := (field_body_standard N D W P).mp hcheck
    rw [hD] at hg hm hu
    exact (every_root_exact_iff hf hi.natDegree_pos N.size r).mpr ⟨W.bits,P.bits,hg.1,hm,hu⟩

#print axioms trim_coefficient
#print axioms trim_flatModulus
#print axioms trim_flatU
#print axioms every_root_binary_field_iff
end
end ATG.PaperIVLocal1080
