import FivePowerQuotient
import PaperIVUniformCount1079
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace ATG.PaperIVFieldCoordinate1080
open Polynomial
noncomputable section

/-- For a base cardinal congruent to one modulo four, the full two-adic
part of a root's multiplicative order forces its extension degree. -/
theorem twoPart_dvd_degree (q d c n : ℕ) (hq : 1 < q)
    (h4 : 4 ∣ (q : ℤ)-1) (hodd : ¬ (2 : ℤ) ∣ (q : ℤ))
    (hc : emultiplicity (2 : ℤ) ((q : ℤ)-1) = (c : ENat))
    (h : (2 : ℕ)^(c+n) ∣ q^d-1) : 2^n ∣ d := by
  have hI : (2 : ℤ)^(c+n) ∣ ((q^d-1 : ℕ) : ℤ) := by exact_mod_cast h
  rw [Nat.cast_sub (Nat.one_le_pow d q (by omega))] at hI
  push_cast at hI
  have hl := pow_dvd_iff_le_emultiplicity.mp hI
  have hm := Int.two_pow_sub_pow' (x:=(q:ℤ)) (y:=1) d h4 hodd
  rw [one_pow,hc] at hm
  rw [hm,Nat.cast_add] at hl
  have hk := (ENat.add_le_add_iff_left (by simp : (c : ENat) ≠ ⊤)).mp hl
  have hd : (2 : ℤ)^n ∣ (d : ℤ) := pow_dvd_iff_le_emultiplicity.mpr hk
  exact_mod_cast hd

/-- An element of exact two-power order has roots of exact larger order. -/
theorem root_order {K : Type*} [Field K] {a r : K} (n c : ℕ)
    (hc : 0<c) (ha : orderOf a=2^c) (h : r^(2^n)=a) :
    orderOf r=2^(c+n) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hnot : ¬ r^(2^((c-1)+n))=1 := by
    rw [add_comm,pow_add,pow_mul,h]
    intro hb
    have hd := orderOf_dvd_of_pow_eq_one hb
    rw [ha] at hd
    exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide) (by omega : c-1<c))) (Nat.le_of_dvd (by positivity) hd)
  have hfin : r^(2^(((c-1)+n)+1))=1 := by
    have he : (c-1)+n+1=n+c := by omega
    rw [he,pow_add,pow_mul,h,← ha,pow_orderOf_eq_one]
  have ho := orderOf_eq_prime_pow hnot hfin
  convert ho using 2 <;> omega

theorem residue_degree {K : Type*} [Field K] [Fintype K]
    (q c n : ℕ) (hq : Fintype.card K=q) (hq1 : 1<q)
    (h4 : 4 ∣ (q : ℤ)-1) (hodd : ¬ (2:ℤ)∣(q:ℤ))
    (hc : emultiplicity (2:ℤ) ((q:ℤ)-1) = (c:ENat)) (hc0 : 0<c)
    {g : K[X]} (hg : Irreducible g) {a : K} (ha : orderOf a=2^c)
    {r : AdjoinRoot g} (hr : r^(2^n)=algebraMap K (AdjoinRoot g) a) :
    2^n ∣ g.natDegree := by
  letI : Fact (Irreducible g) := ⟨hg⟩
  let pb := AdjoinRoot.powerBasis (f:=g) hg.ne_zero
  letI : Fintype (AdjoinRoot g) := Fintype.ofEquiv _ pb.basis.equivFun.toEquiv.symm
  have hcard : Fintype.card (AdjoinRoot g)=q^g.natDegree := by
    rw [Module.card_fintype pb.basis, hq,Fintype.card_fin]
    rfl
  have hma : orderOf (algebraMap K (AdjoinRoot g) a)=2^c := by
    exact (orderOf_injective (algebraMap K (AdjoinRoot g)).toMonoidHom
      (algebraMap K (AdjoinRoot g)).injective a).trans ha
  have ho := root_order n c hc0 hma hr
  have hne : r≠0 := by
    intro hz
    rw [hz,orderOf_zero] at ho
    have : 1 < (2:ℕ)^(c+n) := Nat.one_lt_pow (by omega) (by decide)
    omega
  have hd := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one r hne)
  rw [ho,hcard] at hd
  exact twoPart_dvd_degree q _ c n hq1 h4 hodd hc hd

/-- An exact genuine irreducible binomial at any suitable finite cardinal. -/
theorem binomial_irreducible {K : Type*} [Field K] [Fintype K]
    (q c n : ℕ) (hq : Fintype.card K=q) (hq1 : 1<q)
    (h4 : 4 ∣ (q : ℤ)-1) (hodd : ¬ (2:ℤ)∣(q:ℤ))
    (hc : emultiplicity (2:ℤ) ((q:ℤ)-1) = (c:ENat)) (hc0 : 0<c)
    (a : K) (ha : orderOf a=2^c) :
    Irreducible (X^(2^n)-C a : K[X]) := by
  let f : K[X] := X^(2^n)-C a
  have hdeg : f.natDegree=2^n := natDegree_X_pow_sub_C
  have hfpos : 0<f.natDegree := hdeg ▸ (by positivity : 0<2^n)
  have hf0 : f≠0 := by intro hz; simp [hz] at hfpos
  obtain ⟨g,hg,hgf⟩ := exists_irreducible_of_natDegree_pos hfpos
  letI : Fact (Irreducible g) := ⟨hg⟩
  have hz : AdjoinRoot.mk g f=0 := (AdjoinRoot.mk_eq_zero).mpr hgf
  have hr : (AdjoinRoot.root g)^(2^n)=(algebraMap K (AdjoinRoot g)) a := by
    change AdjoinRoot.mk g (X^(2^n)-C a)=0 at hz
    rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at hz
    exact sub_eq_zero.mp hz
  have hd := residue_degree q c n hq hq1 h4 hodd hc hc0 hg ha hr
  have hle : f.natDegree≤g.natDegree := hdeg ▸ Nat.le_of_dvd hg.natDegree_pos hd
  exact (associated_of_dvd_of_natDegree_le hgf hf0 hle).irreducible_iff.mp hg

/-- No suitable coefficient need be assumed: the cyclic unit group has an
element of exact order equal to the full two-part of its cardinality. -/
theorem exists_binomial_coefficient {K : Type*} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) :
    ∃ a : K, ∀ n : ℕ, Irreducible (X^(2^n)-C a : K[X]) := by
  classical
  let q := Fintype.card K
  have hq1 : 1<q := Fintype.one_lt_card
  have hq4 : q % 4 = 1 := hq
  have h4 : 4 ∣ (q:ℤ)-1 := by omega
  have hodd : ¬(2:ℤ)∣(q:ℤ) := by omega
  have hf : FiniteMultiplicity (2:ℤ) ((q:ℤ)-1) :=
    Int.finiteMultiplicity_iff.mpr ⟨by decide,by omega⟩
  let c := multiplicity (2:ℤ) ((q:ℤ)-1)
  have hc : emultiplicity (2:ℤ) ((q:ℤ)-1) = (c:ENat) := hf.emultiplicity_eq_multiplicity
  have h2 : (2:ℤ) ∣ (q:ℤ)-1 := dvd_trans (by decide) h4
  have hc0 : 0<c := by
    have hd := pow_dvd_iff_le_emultiplicity.mp (show (2:ℤ)^1 ∣ (q:ℤ)-1 by simpa using h2)
    rw [hc] at hd
    exact_mod_cast hd
  have hdI : (2:ℤ)^c ∣ (q:ℤ)-1 := pow_dvd_iff_le_emultiplicity.mpr (by rw [hc])
  have hd : (2:ℕ)^c ∣ q-1 := by
    have hcsub : ((q-1 : ℕ):ℤ) = (q:ℤ)-1 := by omega
    rw [← hcsub] at hdI
    exact_mod_cast hdI
  have hdu : (2:ℕ)^c ∣ Fintype.card Kˣ := by rw [Fintype.card_units]; exact hd
  have hcount := IsCyclic.card_orderOf_eq_totient (α:=Kˣ) hdu
  have hpos : 0 < Nat.totient (2^c) := Nat.totient_pos.mpr (by positivity)
  have hnonempty := Finset.card_pos.mp (hcount ▸ hpos)
  obtain ⟨a,ha⟩ := hnonempty
  have hao : orderOf a=2^c := (Finset.mem_filter.mp ha).2
  refine ⟨(a:K),fun n => ?_⟩
  exact binomial_irreducible q c n rfl hq1 h4 hodd hc hc0 _ (orderOf_units.trans hao)

/-- A nonsquare supplies an actual irreducible quadratic without assuming
an arbitrary field presentation. -/
theorem nonsquare_quadratic {K : Type*} [Field K] {b : K}
    (hb : ¬ IsSquare b) : Irreducible (X^2-C b : K[X]) := by
  let f : K[X] := X^2-C b
  have hdeg : f.natDegree=2 := natDegree_X_pow_sub_C
  have hfpos : 0<f.natDegree := by rw [hdeg]; decide
  have hf0 : f≠0 := by intro hz; simp [hz] at hfpos
  obtain ⟨g,hg,hgf⟩ := exists_irreducible_of_natDegree_pos hfpos
  have hp := hg.natDegree_pos
  have hle := natDegree_le_of_dvd hgf hf0
  have hnot : g.natDegree ≠ 1 := by
    intro hd
    obtain ⟨x,hx⟩ := exists_root_of_degree_eq_one
      ((degree_eq_iff_natDegree_eq_of_pos (by decide : 0<1)).mpr hd)
    have hfx : IsRoot f x := dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hx).trans hgf)
    have hx' : x^2=b := by
      change eval x (X^2-C b)=0 at hfx
      simpa only [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] using hfx
    exact hb ⟨x,by rw [← hx',pow_two]⟩
  have hle' : f.natDegree≤g.natDegree := by omega
  exact (associated_of_dvd_of_natDegree_le hgf hf0 hle').irreducible_iff.mp hg

def powerBinomial {K : Type*} [Ring K] (a : K) (n : ℕ) : K[X] := X^(2^n)-C a

/-- Every odd prime admits a literal quadratic base and a coefficient
giving genuine irreducible extensions of every binary-power degree. -/
theorem oddPrime_field_binomial (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ (b : ZMod p), ∃ (hb : Irreducible (X^2-C b : (ZMod p)[X])),
      letI : Fact p.Prime := ⟨hp⟩
      letI : Fact (Irreducible (X^2-C b : (ZMod p)[X])) := ⟨hb⟩
      ∃ a : AdjoinRoot (X^2-C b : (ZMod p)[X]),
        ∀ n : ℕ, Irreducible (powerBinomial a n) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,hb⟩ := FiniteField.exists_nonsquare (F:=ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hi := nonsquare_quadratic hb
  let f : (ZMod p)[X] := X^2-C b
  letI : Fact (Irreducible f) := ⟨hi⟩
  let pb := AdjoinRoot.powerBasis (f:=f) hi.ne_zero
  letI : Fintype (AdjoinRoot f) := Fintype.ofEquiv _ pb.basis.equivFun.toEquiv.symm
  have hd : f.natDegree=2 := natDegree_X_pow_sub_C
  have hcard : Fintype.card (AdjoinRoot f)=p^2 := by
    rw [Module.card_fintype pb.basis,ZMod.card,Fintype.card_fin]
    change p^f.natDegree=p^2
    rw [hd]
  have hpodd : p%2=1 := by obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2; omega
  have hq4 : Fintype.card (AdjoinRoot f)%4=1 := by
    rw [hcard]
    rw [show p = 2*(p/2)+1 by omega]
    have hh : (2*(p/2)+1)^2 = 4*((p/2)^2+(p/2))+1 := by ring
    rw [hh]
    simp
  exact ⟨b,hi,exists_binomial_coefficient hq4⟩

#print axioms twoPart_dvd_degree
#print axioms root_order
#print axioms residue_degree
#print axioms binomial_irreducible
#print axioms exists_binomial_coefficient
#print axioms nonsquare_quadratic
#print axioms oddPrime_field_binomial

end
end ATG.PaperIVFieldCoordinate1080
