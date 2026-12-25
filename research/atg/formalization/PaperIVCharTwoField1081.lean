import PaperIVTrueFieldCount1080
namespace ATG.PaperIVCharTwoField1081
open Polynomial
noncomputable section

theorem threePart_four (d : ℕ) :
    emultiplicity (3:ℤ) ((4:ℤ)^d-1) =
       1 + emultiplicity (3:ℤ) (d:ℤ) := by
  have h := Int.emultiplicity_pow_sub_pow (p:=3) (by decide) (by decide)
    (x:=4) (y:=1) (by norm_num) (by norm_num) d
  rw [one_pow] at h
  change emultiplicity (3:ℤ) ((4:ℤ)^d-1) = emultiplicity (3:ℤ) ((4:ℤ)-1) + emultiplicity (3:ℕ) d at h
  have hm : emultiplicity (3:ℤ) ((4:ℤ)-1)=1 := by
    apply emultiplicity_eq_coe.mpr
    constructor <;> norm_num
  rw [hm] at h
  have hc : emultiplicity (3:ℤ) (d:ℤ) = emultiplicity (3:ℕ) d := Int.natCast_emultiplicity 3 d
  rw [hc]
  exact h

theorem threePart_dvd_degree (n d : ℕ) (h : 3^(n+1) ∣ 4^d-1) :
    3^n ∣ d := by
  have hI : (3:ℤ)^(n+1) ∣ ((4^d-1:ℕ):ℤ) := by exact_mod_cast h
  rw [Nat.cast_sub (Nat.one_le_pow d 4 (by decide))] at hI
  push_cast at hI
  have hl := pow_dvd_iff_le_emultiplicity.mp hI
  rw [threePart_four,Nat.cast_add] at hl
  have hk : (n:ENat) ≤ emultiplicity (3:ℤ) (d:ℤ) := by
    apply (ENat.add_le_add_iff_left (by simp : (1:ENat)≠⊤)).mp
    simpa [add_comm] using hl
  have hd : (3:ℤ)^n ∣ (d:ℤ) := pow_dvd_iff_le_emultiplicity.mpr hk
  exact_mod_cast hd

theorem root_order {K : Type*} [Field K] {a r : K} (n : ℕ)
    (ha : orderOf a=3) (h : r^(3^n)=a) : orderOf r=3^(n+1) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hn : r^(3^n)≠1 := by rw [h]; intro he; rw [he,orderOf_one] at ha; omega
  have hf : r^(3^(n+1))=1 := by rw [pow_succ,pow_mul,h,← ha,pow_orderOf_eq_one]
  exact orderOf_eq_prime_pow hn hf

theorem residue_degree {K : Type*} [Field K] [Fintype K]
    (hq : Fintype.card K=4) (n : ℕ)
    {g : K[X]} (hg : Irreducible g) {a : K} (ha : orderOf a=3)
    {r : AdjoinRoot g} (hr : r^(3^n)=algebraMap K (AdjoinRoot g) a) :
    3^n ∣ g.natDegree := by
  letI : Fact (Irreducible g) := ⟨hg⟩
  let pb := AdjoinRoot.powerBasis (f:=g) hg.ne_zero
  letI : Fintype (AdjoinRoot g) := Fintype.ofEquiv _ pb.basis.equivFun.toEquiv.symm
  have hcard : Fintype.card (AdjoinRoot g)=4^g.natDegree := by
    rw [Module.card_fintype pb.basis, hq,Fintype.card_fin]
    rfl
  have hma : orderOf (algebraMap K (AdjoinRoot g) a)=3 :=
    (orderOf_injective (algebraMap K (AdjoinRoot g)).toMonoidHom
      (algebraMap K (AdjoinRoot g)).injective a).trans ha
  have ho := root_order n hma hr
  have hne : r≠0 := by
    intro hz
    rw [hz,orderOf_zero] at ho
    have : 1 < (3:ℕ)^(n+1) := Nat.one_lt_pow (by omega) (by decide)
    omega
  have hd := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one r hne)
  rw [ho,hcard] at hd
  exact threePart_dvd_degree n _ hd

theorem ternary_binomial_irreducible {K : Type*} [Field K] [Fintype K]
    (hq : Fintype.card K=4) (n : ℕ)
    (a : K) (ha : orderOf a=3) : Irreducible (X^(3^n)-C a : K[X]) := by
  let f : K[X] := X^(3^n)-C a
  have hdeg : f.natDegree=3^n := natDegree_X_pow_sub_C
  have hfpos : 0<f.natDegree := hdeg ▸ (by positivity : 0<3^n)
  have hf0 : f≠0 := by intro hz; simp [hz] at hfpos
  obtain ⟨g,hg,hgf⟩ := exists_irreducible_of_natDegree_pos hfpos
  letI : Fact (Irreducible g) := ⟨hg⟩
  have hz : AdjoinRoot.mk g f=0 := (AdjoinRoot.mk_eq_zero).mpr hgf
  have hr : (AdjoinRoot.root g)^(3^n)=(algebraMap K (AdjoinRoot g)) a := by
    change AdjoinRoot.mk g (X^(3^n)-C a)=0 at hz
    rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at hz
    exact sub_eq_zero.mp hz
  have hd := residue_degree hq n hg ha hr
  have hle : f.natDegree≤g.natDegree := hdeg ▸ Nat.le_of_dvd hg.natDegree_pos hd
  exact (associated_of_dvd_of_natDegree_le hgf hf0 hle).irreducible_iff.mp hg

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
def quad : (ZMod 2)[X] := X^2+X+1
theorem quad_degree : quad.natDegree=2 := by
  have h : (X+(1:(ZMod 2)[X])).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (by simp)
  rw [quad,add_assoc]
  rw [natDegree_add_eq_left_of_natDegree_lt (by simpa using lt_of_le_of_lt h (by decide : 1<2))]
  simp
theorem quad_monic : quad.Monic := by
  unfold quad
  rw [add_assoc]
  apply Monic.add_of_left
  · exact monic_X_pow _
  · have h : (X+(1:(ZMod 2)[X])).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (by simp)
    have hd : (X+(1:(ZMod 2)[X])).degree ≤ (1:WithBot ℕ) :=
      degree_le_natDegree.trans (by exact_mod_cast h)
    exact hd.trans_lt (by simp)
theorem quad_no_root (x : ZMod 2) : ¬ IsRoot quad x := by
  fin_cases x <;> norm_num [quad,IsRoot] <;> decide
theorem quad_irreducible : Irreducible quad := by
  have hfpos : 0<quad.natDegree := by rw [quad_degree]; decide
  obtain ⟨g,hg,hgf⟩ := exists_irreducible_of_natDegree_pos hfpos
  have hp := hg.natDegree_pos
  have hle := natDegree_le_of_dvd hgf quad_monic.ne_zero
  have hnot : g.natDegree ≠ 1 := by
    intro hd
    obtain ⟨x,hx⟩ := exists_root_of_degree_eq_one
      ((degree_eq_iff_natDegree_eq_of_pos (by decide : 0<1)).mpr hd)
    exact quad_no_root x (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hx).trans hgf))
  have hle' : quad.natDegree≤g.natDegree := by rw [quad_degree] at *; omega
  exact (associated_of_dvd_of_natDegree_le hgf quad_monic.ne_zero hle').irreducible_iff.mp hg

abbrev F4 := AdjoinRoot quad
local instance : Fact (Irreducible quad) := ⟨quad_irreducible⟩
local instance : Fintype F4 := Fintype.ofEquiv _ (AdjoinRoot.powerBasis (f:=quad) quad_monic.ne_zero).basis.equivFun.toEquiv.symm
theorem F4_card : Fintype.card F4=4 := by
  rw [Module.card_fintype (AdjoinRoot.powerBasis (f:=quad) quad_monic.ne_zero).basis,
    ZMod.card,Fintype.card_fin]
  change 2^quad.natDegree=4
  rw [quad_degree]
  decide
def a4 : F4 := AdjoinRoot.root quad
theorem a4_relation : a4^2+a4+1=0 := by
  have h : AdjoinRoot.mk quad quad=0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
  change AdjoinRoot.mk quad (X^2+X+1)=0 at h
  rw [map_add,map_add,map_pow,AdjoinRoot.mk_X,map_one] at h
  exact h
theorem a4_order : orderOf a4=3 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hne : a4≠1 := by
    intro h
    have hz := a4_relation
    rw [h] at hz
    norm_num at hz
    letI : CharP F4 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F4).injective 2
    exact (by decide : ¬(2:ℕ)∣3) ((CharP.cast_eq_zero_iff F4 2 3).mp hz)
  have hcube : a4^3=1 := by
    calc
      a4^3 = (a4-1)*(a4^2+a4+1)+1 := by ring
      _ = 1 := by rw [a4_relation,mul_zero,zero_add]
  have hf : a4^(3^(0+1))=1 := by simpa using hcube
  have hn : ¬a4^(3^0)=1 := by simpa using hne
  simpa using orderOf_eq_prime_pow hn hf
theorem F4_primitive : ∃ a : F4, orderOf a=3 := ⟨a4,a4_order⟩
theorem F4_binomial (n : ℕ) : Irreducible (X^(3^n)-C a4 : F4[X]) :=
  ternary_binomial_irreducible F4_card n a4 a4_order

#print axioms threePart_four
#print axioms threePart_dvd_degree
#print axioms root_order
#print axioms residue_degree
#print axioms ternary_binomial_irreducible
#print axioms quad_degree
#print axioms quad_monic
#print axioms quad_no_root
#print axioms quad_irreducible
#print axioms F4_card
#print axioms a4_relation
#print axioms F4_primitive
#print axioms a4_order
#print axioms F4_binomial
end
end ATG.PaperIVCharTwoField1081
