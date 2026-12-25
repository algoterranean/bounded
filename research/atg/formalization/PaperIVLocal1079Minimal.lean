import PaperIVLocal1079Geometry

namespace ATG.PaperIVLocal1079
set_option linter.unusedSimpArgs false
open ATG.FiveBoundedRecord ATG.FivePowerQuotient ATG.FiveFlatCode ATG.FiveSquaringRecord
open ATG.FivePowerPath Polynomial
open scoped BigOperators
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable section

/-- The original standard witness construction with its exact field modulus
and exact coefficient words exposed in the conclusion, not erased by ∃. -/
theorem explicit_minimal_record (n : Nat) :
    Check n (2^(n+1)) (encode n (2^(n+1)) (witnessData n)) := by
  let d := 2^(n+1)
  let g := witnessData n
  let W := encode n d g
  have hp : 0<d := Nat.two_pow_pos _
  change Check n d W
  refine ⟨encoded_full n d g,⟨hp,?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro i hi j hj hle
    constructor
    · apply encode_value (by decide : 0≤3) hi hj (by omega) (by decide : 0≤4)
      simp only [g,witnessData,if_pos rfl,Nat.cast_zero]
      exact coeff_eq_zero_of_natDegree_lt ((encR_degree n i).trans_le hle)
    · apply encode_value (by decide : 1≤3) hi hj (by omega) (by decide : 0≤4)
      simp only [g,witnessData,if_neg (by decide : ¬1=0),if_pos rfl,Nat.cast_zero]
      exact coeff_eq_zero_of_natDegree_lt ((encQ_degree n i).trans_le hle)
  · apply encode_value (by decide : 2≤3) (by omega) (by omega) (by omega) (by decide : 1≤4)
    simpa [g,witnessData] using encF_leading n
  · intro j hj hlt
    apply encode_value (by decide : 2≤3) (by omega) hj (by omega) (by decide : 0≤4)
    simp only [g,witnessData,if_neg (by decide : ¬2=0),if_neg (by decide : ¬2=1),if_pos rfl,Nat.cast_zero]
    exact coeff_eq_zero_of_natDegree_lt ((encF_degree n).symm ▸ hlt)
  · apply encode_value (by decide : 0≤3) le_rfl (by omega) (by omega) (by decide : 2≤4)
    simp [g,witnessData,encR,powRow_poly]
  · intro j hj hj0
    apply encode_value (by decide : 0≤3) le_rfl hj (by omega) (by decide : 0≤4)
    simp [g,witnessData,encR,powRow_poly,coeff_C,show j≠0 by omega]
  · intro i hi j hj
    refine ⟨?_,?_,?_⟩
    · apply encode_value (by decide : 3≤3) (by omega) hj (by omega) (by decide : 0≤4)
      simp [g,witnessData]
    · let v := (g 3 i j (j+1)).val
      refine ⟨v,val_le4 _,?_,?_⟩
      · exact (encode_cell (by decide : 3≤3) (by omega) hj (by omega) (val_le4 _)).mpr rfl
      · apply encode_value (by decide : 0≤3) (by omega) hj (by omega) (val_le4 _)
        change (encR n (i+1)).coeff j = (v:F5)
        rw [show (v:F5)=g 3 i j (j+1) by exact ZMod.natCast_zmod_val _]
        exact (accumulator_final n i j hi).symm
    · intro k hk l hl he
      let a := (g 0 i k 0).val
      let b := (g 0 i l 0).val
      let c := (g 1 i k 0).val
      let e := (g 2 0 l 0).val
      let u := (g 3 i j k).val
      let v := (g 3 i j (k+1)).val
      have ha : a≤4 := val_le4 _
      have hb : b≤4 := val_le4 _
      have hc : c≤4 := val_le4 _
      have he' : e≤4 := val_le4 _
      have hu : u≤4 := val_le4 _
      have hv : v≤4 := val_le4 _
      refine ⟨a,ha,b,hb,c,hc,e,he',u,hu,v,hv,
        (encode_cell (by decide : 0≤3) (by omega) (by omega) (by omega) ha).mpr rfl,
        (encode_cell (by decide : 0≤3) (by omega) (by omega) (by omega) hb).mpr rfl,
        (encode_cell (by decide : 1≤3) (by omega) (by omega) (by omega) hc).mpr rfl,
        (encode_cell (by decide : 2≤3) (by omega) (by omega) (by omega) he').mpr rfl,
        (encode_cell (by decide : 3≤3) (by omega) hj (by omega) hu).mpr rfl,
        (encode_cell (by decide : 3≤3) (by omega) hj (by omega) hv).mpr rfl,?_⟩
      have hmul1 := Nat.mul_le_mul ha hb
      have hmul2 := Nat.mul_le_mul hc he'
      apply sameMod_of_field _ _ (by omega) (by omega)
      push_cast
      dsimp [a,b,c,e,u,v]
      simp only [ZMod.natCast_zmod_val]
      exact data_recurrence n i j k l he

def standardW (n : Nat) := encode n (2^(n+1)) (witnessData n)

theorem standard_exact_modulus (n : Nat) :
    flatModulus (2^(n+1)) (standardW n) = polynomial n := by
  have h := explicit_minimal_record n
  have hEnc : encF n = polynomial n := by
    unfold encF polynomial
    exact exact_modulus n
  rw [← hEnc]
  ext j
  unfold flatModulus fVal standardW
  rw [coeff_polyOf]
  by_cases hj : j≤2^(n+1)
  · rw [if_pos hj]
    have hw := mark_value h.1 (t:=2) (i:=0) (j:=j) (k:=0)
      (by omega) (by omega) (by omega) (by omega)
      (v:=((encF n).coeff j).val) (val_le4 _)
      ((encode_cell (n:=n) (d:=2^(n+1)) (g:=witnessData n) (t:=2) (i:=0) (j:=j) (k:=0)
        (by omega) (by omega) (by omega) (by omega) (val_le4 _)).mpr (by simp [witnessData]))
    simpa only [ZMod.natCast_zmod_val] using hw
  · rw [if_neg hj]
    exact (coeff_eq_zero_of_natDegree_lt (by rw [encF_degree]; omega)).symm

theorem standard_genuine_flat_point (n : Nat) :
    GeoCheck n (2^(n+1)) (standardW n) (pointWord n (2^(n+1)) (standardW n)) ∧
    Irreducible (flatModulus (2^(n+1)) (standardW n)) := by
  refine ⟨lift_original_check (explicit_minimal_record n),?_⟩
  rw [standard_exact_modulus]
  exact (binomialFact n).out

#print axioms explicit_minimal_record
#print axioms standard_exact_modulus
#print axioms standard_genuine_flat_point
end
end ATG.PaperIVLocal1079
