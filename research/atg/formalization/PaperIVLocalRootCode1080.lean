import PaperIVLocalBinaryCode1080

/-! Uniform standard no-loss flat coefficient representation for any actual
root in any positive-degree monic quotient. Unlike the minimal-binomial
example, the modulus is arbitrary and the root is kept exactly. -/
namespace ATG.PaperIVLocal1080
set_option linter.unusedSimpArgs false
open ATG.PaperIVLocal1079 ATG.FiveBoundedRecord ATG.FivePowerQuotient Polynomial
open scoped BigOperators
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable section

def rootData (u q : Nat→F5[X]) (f : F5[X]) : WireData := fun t i j k=>
  if t=0 then (u i).coeff j else if t=1 then (q i).coeff j else if t=2 then f.coeff j
  else ∑ l∈Finset.range k, ((u i).coeff l*(u i).coeff (j-l)-(q i).coeff l*f.coeff (j-l))

theorem root_accum (u q : Nat→F5[X]) (f : F5[X]) (i j : Nat)
    (h : (u i)^2=u (i+1)+q i*f) :
    rootData u q f 3 i j (j+1)=(u (i+1)).coeff j := by
  have hh := congrArg (fun p:F5[X]=>p.coeff j) h
  change ((u i)^2).coeff j=(u (i+1)+q i*f).coeff j at hh
  rw [pow_two,coeff_add,coeff_mul,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>(u i).coeff a*(u i).coeff b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>(q i).coeff a*f.coeff b)] at hh
  simp [rootData,Finset.sum_sub_distrib]
  exact sub_eq_iff_eq_add.mpr hh

theorem root_accum_step (u q : Nat→F5[X]) (f : F5[X]) (i j k l : Nat) (h : k+l=j) :
    rootData u q f 3 i j k+rootData u q f 0 i k 0*rootData u q f 0 i l 0 =
    rootData u q f 3 i j (k+1)+rootData u q f 1 i k 0*rootData u q f 2 0 l 0 := by
  simp [rootData,Finset.sum_range_succ,show j-k=l by omega]
  ring

theorem root_record_check (n d : Nat) (u q : Nat→F5[X]) (f : F5[X])
    (hd : 0<d) (hf : f.Monic) (hfd : f.natDegree=d)
    (hu : ∀ i,(u i).natDegree<d) (hq : ∀ i,(q i).natDegree<d)
    (ht : u (n+1)=C 2)
    (hs : ∀ i≤n,(u i)^2=u (i+1)+q i*f) :
    Check n d (encode n d (rootData u q f)) := by
  let g := rootData u q f
  let W := encode n d g
  refine ⟨encoded_full n d g,⟨hd,?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro i hi j hj hle
    constructor
    · apply encode_value (by decide : 0≤3) hi hj (by omega) (by decide : 0≤4)
      simp [g,rootData,coeff_eq_zero_of_natDegree_lt ((hu i).trans_le hle)]
    · apply encode_value (by decide : 1≤3) hi hj (by omega) (by decide : 0≤4)
      simp [g,rootData,coeff_eq_zero_of_natDegree_lt ((hq i).trans_le hle)]
  · apply encode_value (by decide : 2≤3) (by omega) (by omega) (by omega) (by decide : 1≤4)
    simpa [g,rootData,hfd] using hf.coeff_natDegree
  · intro j hj hlt
    apply encode_value (by decide : 2≤3) (by omega) hj (by omega) (by decide : 0≤4)
    simp [g,rootData,coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree<j)]
  · apply encode_value (by decide : 0≤3) le_rfl (by omega) (by omega) (by decide : 2≤4)
    simp [g,rootData,ht]
  · intro j hj hj0
    apply encode_value (by decide : 0≤3) le_rfl hj (by omega) (by decide : 0≤4)
    simp [g,rootData,ht,coeff_C,show j≠0 by omega]
  · intro i hi j hj
    refine ⟨?_,?_ ,?_⟩
    · apply encode_value (by decide : 3≤3) (by omega) hj (by omega) (by decide : 0≤4)
      simp [g,rootData]
    · let v := (g 3 i j (j+1)).val
      refine ⟨v,val_le4 _,(encode_cell (by omega : 3≤3) (by omega) hj (by omega) (val_le4 _)).mpr rfl,?_⟩
      apply encode_value (by decide : 0≤3) (by omega : i+1≤n+1) hj (by omega) (val_le4 _)
      change (u (i+1)).coeff j=(v:F5)
      rw [show (v:F5)=g 3 i j (j+1) by exact ZMod.natCast_zmod_val _]
      exact (root_accum u q f i j (hs i hi)).symm
    · intro k hk l hl he
      let a := (g 0 i k 0).val
      let b := (g 0 i l 0).val
      let c := (g 1 i k 0).val
      let e := (g 2 0 l 0).val
      let u' := (g 3 i j k).val
      let v := (g 3 i j (k+1)).val
      have ha : a≤4 := val_le4 _
      have hb : b≤4 := val_le4 _
      have hc : c≤4 := val_le4 _
      have he' : e≤4 := val_le4 _
      have hu' : u'≤4 := val_le4 _
      have hv : v≤4 := val_le4 _
      refine ⟨a,ha,b,hb,c,hc,e,he',u',hu',v,hv,
        (encode_cell (by decide : 0≤3) (by omega) (by omega) (by omega) ha).mpr rfl,
        (encode_cell (by decide : 0≤3) (by omega) (by omega) (by omega) hb).mpr rfl,
        (encode_cell (by decide : 1≤3) (by omega) (by omega) (by omega) hc).mpr rfl,
        (encode_cell (by decide : 2≤3) (by omega) (by omega) (by omega) he').mpr rfl,
        (encode_cell (by decide : 3≤3) (by omega) hj (by omega) hu').mpr rfl,
        (encode_cell (by decide : 3≤3) (by omega) hj (by omega) hv).mpr rfl,?_⟩
      have hm1 := Nat.mul_le_mul ha hb
      have hm2 := Nat.mul_le_mul hc he'
      apply sameMod_of_field _ _ (by omega) (by omega)
      push_cast
      dsimp [a,b,c,e,u',v]
      simp only [ZMod.natCast_zmod_val]
      exact root_accum_step u q f i j k l he

theorem root_record_decode (n d : Nat) (u q : Nat→F5[X]) (f : F5[X])
    (W : List Bool) (he : W=encode n d (rootData u q f)) (h : Check n d W)
    (hd : f.natDegree=d) (hu : ∀ i,(u i).natDegree<d) :
    flatModulus d W=f ∧ ∀ i≤n+1,flatU d W i=u i := by
  subst W
  let g := rootData u q f
  constructor
  · ext j
    unfold flatModulus fVal
    rw [coeff_polyOf]
    by_cases hj : j≤d
    · rw [if_pos hj]
      have ha := mark_value h.1 (t:=2) (i:=0) (j:=j) (k:=0)
        (by omega) (by omega) (by omega) (by omega) (v:=(f.coeff j).val) (val_le4 _)
        ((encode_cell (by omega : 2≤3) (by omega) (by omega : j≤d+d) (by omega) (val_le4 _)).mpr (by simp [rootData]))
      simpa only [ZMod.natCast_zmod_val] using ha
    · rw [if_neg hj]
      exact (coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree<j)).symm
  · intro i hi
    ext j
    unfold flatU rVal
    rw [coeff_polyOf]
    by_cases hj : j≤d
    · rw [if_pos hj]
      have ha := mark_value h.1 (t:=0) (i:=i) (j:=j) (k:=0)
        (by omega) hi (by omega) (by omega) (v:=((u i).coeff j).val) (val_le4 _)
        ((encode_cell (by omega : 0≤3) hi (by omega : j≤d+d) (by omega) (val_le4 _)).mpr (by simp [rootData]))
      simpa only [ZMod.natCast_zmod_val] using ha
    · rw [if_neg hj]
      exact (coeff_eq_zero_of_natDegree_lt ((hu i).trans (by omega : d<j))).symm

#print axioms root_accum
#print axioms root_accum_step
#print axioms root_record_check
#print axioms root_record_decode
end
end ATG.PaperIVLocal1080
