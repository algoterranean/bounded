import PaperIVLocal1079Factor

namespace ATG.PaperIVLocal1079
open ATG.FiveBoundedRecord ATG.FivePowerQuotient Polynomial
open ATG.TwoSorted ATG.MonotoneTV0
open ATG.BilinearPath (Line)
open ATG.PaperIVLocal1078
open scoped BigOperators
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable section

def factorData (u v : F5[X]) : WireData := fun t _ j k =>
  if t=0 then u.coeff j else if t=1 then v.coeff j else
  if t=3 then ∑ l ∈ Finset.range k, u.coeff l*v.coeff (j-l) else 0

theorem factor_record_exists {n d : Nat} {W P : List Bool} (h : GeoCheck n d W P)
    (u v : F5[X]) (hu : 0<u.natDegree) (hv : 0<v.natDegree)
    (hm : u*v=flatModulus d W) :
    ∃ Z, FactorCheck n d W Z := by
  have hduv : u.natDegree+v.natDegree=d := by
    rw [← natDegree_mul (ne_zero_of_natDegree_gt hu) (ne_zero_of_natDegree_gt hv),hm]
    exact modulus_degree_exact (geo_to_original h)
  let g := factorData u v
  let Z := encode n d g
  have hfull := encoded_full n d g
  refine ⟨Z,hfull,⟨?_,?_⟩,?_,?_⟩
  · let x := (u.coeff u.natDegree).val
    have hx : x≤4 := val_le4 _
    have hx0 : 0<x := by
      by_contra hn
      have he : x=0 := by omega
      have hh : (u.coeff u.natDegree)=0 := by
        rw [← ZMod.natCast_zmod_val (u.coeff u.natDegree)]
        change (x:F5)=0
        simp [he]
      exact (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hu)) hh
    refine ⟨u.natDegree,by omega,x,hx,hu,hx0,?_⟩
    exact (encode_cell (by omega : 0≤3) (by omega) (by omega : u.natDegree≤d+d) (by omega) hx).mpr rfl
  · let x := (v.coeff v.natDegree).val
    have hx : x≤4 := val_le4 _
    have hx0 : 0<x := by
      by_contra hn
      have he : x=0 := by omega
      have hh : (v.coeff v.natDegree)=0 := by
        rw [← ZMod.natCast_zmod_val (v.coeff v.natDegree)]
        change (x:F5)=0
        simp [he]
      exact (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hv)) hh
    refine ⟨v.natDegree,by omega,x,hx,hv,hx0,?_⟩
    exact (encode_cell (by omega : 1≤3) (by omega) (by omega : v.natDegree≤d+d) (by omega) hx).mpr rfl
  · intro j hj hd
    constructor
    · apply encode_value (by omega : 0≤3) (by omega) hj (by omega) (by omega : 0≤4)
      simp [g,factorData,coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree<j)]
    · apply encode_value (by omega : 1≤3) (by omega) hj (by omega) (by omega : 0≤4)
      simp [g,factorData,coeff_eq_zero_of_natDegree_lt (by omega : v.natDegree<j)]
  · intro j hj
    refine ⟨?_,?_,?_⟩
    · apply encode_value (by omega : 3≤3) (by omega) hj (by omega) (by omega : 0≤4)
      simp [g,factorData]
    · have he : g 3 0 j (j+1)=fVal W j := by
        have hh := congrArg (fun p : F5[X]=>p.coeff j) hm
        change (u*v).coeff j=(flatModulus d W).coeff j at hh
        rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>u.coeff a*v.coeff b),
          flatModulus,coeff_f (geo_to_original h) hj] at hh
        simpa [g,factorData] using hh
      have hspec := read_spec h.1 (t:=2) (i:=0) (j:=j) (k:=0) (by omega) (by omega) hj (by omega)
      let x := readCell W 2 0 j 0
      refine ⟨x,hspec.1,?_ ,(hspec.2 _ hspec.1).mpr rfl⟩
      apply encode_value (by omega : 3≤3) (by omega) hj (by omega) hspec.1
      exact he
    · intro k hk l hl he
      let a := (u.coeff k).val
      let b := (v.coeff l).val
      let c := (g 3 0 j k).val
      let e := (g 3 0 j (k+1)).val
      have ha : a≤4 := val_le4 _
      have hb : b≤4 := val_le4 _
      have hc : c≤4 := val_le4 _
      have he' : e≤4 := val_le4 _
      refine ⟨a,ha,b,hb,c,hc,e,he',
        (encode_cell (by omega : 0≤3) (by omega) (by omega : k≤d+d) (by omega) ha).mpr rfl,
        (encode_cell (by omega : 1≤3) (by omega) (by omega : l≤d+d) (by omega) hb).mpr rfl,
        (encode_cell (by omega : 3≤3) (by omega) hj (by omega : k≤d+d+1) hc).mpr rfl,
        (encode_cell (by omega : 3≤3) (by omega) hj (by omega : k+1≤d+d+1) he').mpr rfl,?_⟩
      have hmul := Nat.mul_le_mul ha hb
      apply sameMod_of_field _ _ (by omega) (by omega)
      push_cast
      dsimp [a,b,c,e]
      simp only [ZMod.natCast_zmod_val]
      simp [g,factorData,Finset.sum_range_succ,show j-k=l by omega]

theorem no_factor_iff_irreducible {n d : Nat} {W P : List Bool} (h : GeoCheck n d W P) :
    (∀ Z, ¬ FactorCheck n d W Z) ↔ Irreducible (flatModulus d W) := by
  constructor
  · intro hn
    have hd : 0<(flatModulus d W).natDegree := by
      rw [flatModulus,modulus_degree_exact (geo_to_original h)]
      exact h.2.1.1
    have hf : flatModulus d W ≠ 0 := ne_zero_of_natDegree_gt hd
    refine ⟨not_isUnit_of_natDegree_pos _ hd,?_⟩
    intro u v he
    by_contra hno
    push_neg at hno
    have hu0 : u≠0 := by intro hh; exact hf (by rw [he,hh,zero_mul])
    have hv0 : v≠0 := by intro hh; exact hf (by rw [he,hh,mul_zero])
    have hp (p : F5[X]) (hp0 : p≠0) (hpu : ¬IsUnit p) : 0<p.natDegree := by
      by_contra h
      have hd : p.natDegree=0 := by omega
      have e := eq_C_of_natDegree_eq_zero hd
      apply hpu
      apply Polynomial.isUnit_iff.mpr
      refine ⟨p.coeff 0, isUnit_iff_ne_zero.mpr ?_,e.symm⟩
      intro h0
      exact hp0 (by rw [e,h0,C_0])
    obtain ⟨Z,hZ⟩ := factor_record_exists h u v (hp u hu0 hno.1) (hp v hv0 hno.2) he.symm
    exact hn Z hZ
  · intro hi Z
    exact genuine_has_no_factor h hi

/-- The actual literal universal formula is standard-equivalent to the
mathematical irreducibility property, with no implicit factor oracle. -/
theorem no_factor_formula_iff {n d : Nat} {W P : List Bool} (h : GeoCheck n d W P) :
    (∀ Z : List Bool, ¬ Eval ATG.NonstandardStrings.stdModel (env n d) (geoSEnv Z W) FactorSyn.check) ↔
    Irreducible (flatModulus d W) := by
  simp only [factor_formula_standard]
  exact no_factor_iff_irreducible h

/-- The certified modulus itself, rather than a possibly smaller residue
field, is genuine, and the actual supplied flat coordinates give its point. -/
theorem certified_modulus_point {n d : Nat} {W P : List Bool}
    (h : GeoCheck n d W P) (hn : ∀ Z : List Bool, ¬ FactorCheck n d W Z) :
    ∃ hg : Irreducible (flatModulus d W),
      (letI : Fact (Irreducible (flatModulus d W)) := ⟨hg⟩
       ThreePoint (AdjoinRoot (flatModulus d W)) n 2) := by
  have hg := (no_factor_iff_irreducible h).mp hn
  letI : Fact (Irreducible (flatModulus d W)) := ⟨hg⟩
  obtain ⟨x,y,_,he,hr,ht⟩ := geo_decodes_point h (flatModulus d W) dvd_rfl
  exact ⟨hg,x,y,he,hr,ht⟩

#print axioms factor_record_exists
#print axioms no_factor_iff_irreducible
#print axioms no_factor_formula_iff
#print axioms certified_modulus_point
end
end ATG.PaperIVLocal1079
