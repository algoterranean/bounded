import PaperIVLocal1079Model

/-! The physical point-coordinate arrays decode to the actual 3-local
homogeneous point system in any genuine irreducible factor of the supplied
monic quotient modulus. This does not trust an irreducible flag. -/
namespace ATG.PaperIVLocal1079
open ATG.FiveBoundedRecord ATG.FivePowerQuotient Polynomial
open ATG.BilinearPath (Line)
open ATG.PaperIVLocal1078
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable section

def flatModulus (d : Nat) (W : List Bool) : F5[X] := polyOf d (fVal W)
def flatU (d : Nat) (W : List Bool) (i : Nat) : F5[X] := polyOf d (rVal W i)
def flatPivot (d : Nat) (P : List Bool) (t i : Nat) : F5[X] :=
  polyOf d (fun j=> (readCell P t i j 0 : F5))

theorem decoded_copy {n d : Nat} {W P : List Bool} (h : GeoCheck n d W P)
    {i : Nat} (hi : i≤n) : flatU d W i=flatU d P i := by
  ext j
  unfold flatU
  rw [coeff_polyOf,coeff_polyOf]
  by_cases hj : j≤d
  · rw [if_pos hj,if_pos hj]
    have hh := read_spec h.1 (t:=0) (i:=i) (j:=j) (k:=0)
      (by omega) (by omega) (by omega) (by omega)
    have hmark : R W i j (readCell W 0 i j 0) := (hh.2 _ hh.1).mpr rfl
    have hp := (h.2.2.2.2.1 i hi j (by omega) _ hh.1).mp hmark
    unfold rVal
    exact (mark_value h.2.2.2.1 (by omega : 0≤3) (by omega : i≤n+1)
      (by omega : j≤d+d) (by omega : 0≤d+d+1) hh.1 hp).symm
  · rw [if_neg hj,if_neg hj]

theorem decoded_pivots {n d : Nat} {W P : List Bool} (h : GeoCheck n d W P)
    {i : Nat} (hi : i≤n) {t : Nat} (ht : t=1 ∨ t=2) :
    flatPivot d P t i = 1 := by
  ext j
  unfold flatPivot
  rw [coeff_polyOf,coeff_one]
  by_cases hj : j≤d
  · rw [if_pos hj]
    obtain ⟨hz,hp⟩ := h.2.2.2.2.2.1 i hi j (by omega)
    by_cases he : j=0
    · subst j
      rw [if_pos rfl]
      have hm : Cell P t i 0 0 1 := by
        rcases ht with rfl|rfl
        · exact (hz rfl).1
        · exact (hz rfl).2
      exact mark_value h.2.2.2.1 (v:=1) (by omega) (by omega) (by omega) (by omega) (by omega) hm
    · rw [if_neg he]
      have hm : Cell P t i j 0 0 := by
        rcases ht with rfl|rfl
        · exact (hp (by omega)).1
        · exact (hp (by omega)).2
      exact mark_value h.2.2.2.1 (v:=0) (by omega) (by omega) (by omega) (by omega) (by omega) hm
  · rw [if_neg hj,if_neg (by omega : j≠0)]

theorem decoded_geo_step {n d : Nat} {W P : List Bool} (h : GeoCheck n d W P)
    {i : Nat} (hi : i≤n) :
    flatU d W i * flatU d P i =
      flatU d W (i+1)+polyOf d (qVal W i)*flatModulus d W := by
  rw [← decoded_copy h hi,←pow_two]
  exact decoded_step (geo_to_original h) hi

theorem decoded_geo_terminal {n d : Nat} {W P : List Bool} (h : GeoCheck n d W P) :
    flatU d W (n+1)=C 2 := decoded_terminal (geo_to_original h)

/-- Read actual point coordinates through a genuine residue field map.
The separate factor strings are not replaced by arbitrary root witnesses. -/
theorem geo_decodes_point {n d : Nat} {W P : List Bool}
    (h : GeoCheck n d W P) (g : F5[X]) [hg : Fact (Irreducible g)]
    (hdiv : g∣flatModulus d W) :
    ∃ x y : Nat→Line (AdjoinRoot g),
      (∀ i≤n, (x i).u=AdjoinRoot.mk g (flatU d W i) ∧
        (x i).v=AdjoinRoot.mk g (flatPivot d P 1 i) ∧
        (y i).u=AdjoinRoot.mk g (flatU d P i) ∧
        (y i).v=AdjoinRoot.mk g (flatPivot d P 2 i)) ∧
      (∀ i≤n,copyRow (x i) (y i)) ∧
      (∀ i<n,threeRow (x i) (y i) (x (i+1))) ∧ lastRow (x n) (y n) 2 := by
  let x : Nat→Line (AdjoinRoot g) := fun i=>⟨AdjoinRoot.mk g (flatU d W i),1,Or.inr one_ne_zero⟩
  let y : Nat→Line (AdjoinRoot g) := fun i=>⟨AdjoinRoot.mk g (flatU d P i),1,Or.inr one_ne_zero⟩
  have hz : AdjoinRoot.mk g (flatModulus d W)=0 := AdjoinRoot.mk_eq_zero.mpr hdiv
  have hs (i : Nat) (hi : i≤n) :
      AdjoinRoot.mk g (flatU d W i)*AdjoinRoot.mk g (flatU d P i)=AdjoinRoot.mk g (flatU d W (i+1)) := by
    have he := congrArg (AdjoinRoot.mk g) (decoded_geo_step h hi)
    rw [map_mul,map_add,map_mul,hz,mul_zero,add_zero] at he
    exact he
  refine ⟨x,y,?_ ,?_ ,?_ ,?_⟩
  · intro i hi
    have hv1 := decoded_pivots h hi (t:=1) (Or.inl rfl)
    have hv2 := decoded_pivots h hi (t:=2) (Or.inr rfl)
    simp [x,y,hv1,hv2]
  · intro i hi
    unfold copyRow x y
    simpa using congrArg (AdjoinRoot.mk g) (decoded_copy h hi)
  · intro i hi
    unfold threeRow x y
    simpa using (hs i (Nat.le_of_lt hi)).symm
  · unfold lastRow x y
    simp only [mul_one]
    rw [hs n le_rfl,decoded_geo_terminal h,AdjoinRoot.mk_C,map_ofNat]

theorem geo_has_genuine_residue_field {n d : Nat} {W P : List Bool}
    (h : GeoCheck n d W P) :
    ∃ g : F5[X], ∃ hg : Irreducible g, g∣flatModulus d W ∧
      (letI : Fact (Irreducible g) := ⟨hg⟩
       ThreePoint (AdjoinRoot g) n 2) := by
  have hd : (flatModulus d W).natDegree=d := modulus_degree_exact (geo_to_original h)
  obtain ⟨g,hg,hdiv⟩ := exists_irreducible_of_natDegree_pos (by rw [hd]; exact h.2.1.1)
  letI : Fact (Irreducible g) := ⟨hg⟩
  obtain ⟨x,y,_,he,hr,ht⟩ := geo_decodes_point h g hdiv
  exact ⟨g,hg,hdiv,x,y,he,hr,ht⟩

#print axioms decoded_copy
#print axioms decoded_pivots
#print axioms decoded_geo_step
#print axioms decoded_geo_terminal
#print axioms geo_decodes_point
#print axioms geo_has_genuine_residue_field
end
end ATG.PaperIVLocal1079
