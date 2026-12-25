import FivePowerDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.CharP.Algebra

/-! Degree bound in ANY positive-dimensional monogenic F5 algebra, even a
reducible defining polynomial, and genuine irreducible binomial as corollary.
The lower bound does not require a purported irreducibility test to be sound
because a genuine irreducible residue factor always exists. -/
namespace ATG.FivePowerQuotient
open Polynomial
open ATG.FivePowerDegree
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev F5 := ZMod 5

noncomputable section

theorem residue_degree {g : F5[X]} (hg : Irreducible g) {r : AdjoinRoot g}
    (n : Nat) (h : r^(2^n)=2 ∨ r^(2^n)=3) : 2^n ∣ g.natDegree := by
  letI : Fact (Irreducible g) := ⟨hg⟩
  let pb := AdjoinRoot.powerBasis (f:=g) hg.ne_zero
  letI : Fintype (AdjoinRoot g) := Fintype.ofEquiv _ pb.basis.equivFun.toEquiv.symm
  letI : CharP (AdjoinRoot g) 5 := charP_of_injective_algebraMap (algebraMap F5 (AdjoinRoot g)).injective 5
  have hc : Fintype.card (AdjoinRoot g)=5^g.natDegree := by
    rw [Module.card_fintype pb.basis, ZMod.card,Fintype.card_fin]
    rfl
  exact h.elim (two_root_degree_dvd n g.natDegree hc) (three_root_degree_dvd n g.natDegree hc)

/-- A genuine root in an arbitrary positive-degree polynomial quotient over F5
forces the same lower degree bound. -/
theorem quotient_degree_lower {f : F5[X]} (hf : 0<f.natDegree)
    (n : Nat) (r : AdjoinRoot f) (h : r^(2^n)=2 ∨ r^(2^n)=3) :
    2^n ≤ f.natDegree := by
  obtain ⟨g,hg,hgf⟩ := exists_irreducible_of_natDegree_pos hf
  let φ := AdjoinRoot.algHomOfDvd F5 f g hgf
  have hr : (φ r)^(2^n)=2 ∨ (φ r)^(2^n)=3 := by
    rcases h with h|h
    · exact Or.inl (by simpa only [map_pow,map_ofNat] using congrArg (fun z => φ z) h)
    · exact Or.inr (by simpa only [map_pow,map_ofNat] using congrArg (fun z => φ z) h)
  have hd := residue_degree hg n hr
  have hpos : 0<g.natDegree := hg.natDegree_pos
  exact (Nat.le_of_dvd hpos hd).trans
    (natDegree_le_of_dvd hgf (by intro hz; simp [hz] at hf))

/-- Degree lower plus actual factor of binomial proves irreducibility. -/
theorem binomial_irreducible (n : Nat) (a : F5) (ha : a=2 ∨ a=3) :
    Irreducible (X^(2^n)-C a : F5[X]) := by
  let f : F5[X] := X^(2^n)-C a
  have hdeg : f.natDegree=2^n := natDegree_X_pow_sub_C
  have hfpos : 0<f.natDegree := hdeg ▸ (by positivity : 0<2^n)
  have hf0 : f≠0 := by intro hz; simp [hz] at hfpos
  obtain ⟨g,hg,hgf⟩ := exists_irreducible_of_natDegree_pos hfpos
  have hz : AdjoinRoot.mk g f=0 := (AdjoinRoot.mk_eq_zero).mpr hgf
  have hr : (AdjoinRoot.root g)^(2^n)=(algebraMap F5 (AdjoinRoot g)) a := by
    change AdjoinRoot.mk g (X^(2^n)-C a)=0 at hz
    rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at hz
    exact sub_eq_zero.mp hz
  have hh : (AdjoinRoot.root g)^(2^n)=2 ∨ (AdjoinRoot.root g)^(2^n)=3 := by
    rcases ha with rfl|rfl
    · exact Or.inl (by simpa only [map_ofNat] using hr)
    · exact Or.inr (by simpa only [map_ofNat] using hr)
  have hd := residue_degree hg n hh
  have hpos : 0<g.natDegree := hg.natDegree_pos
  have hle : f.natDegree≤g.natDegree := hdeg ▸ Nat.le_of_dvd hpos hd
  have hassoc := associated_of_dvd_of_natDegree_le hgf hf0 hle
  exact hassoc.irreducible_iff.mp hg

theorem two_binomial_irreducible (n : Nat) :
    Irreducible (X^(2^n)-C (2:F5) : F5[X]) :=
  binomial_irreducible n 2 (Or.inl rfl)

theorem three_binomial_irreducible (n : Nat) :
    Irreducible (X^(2^n)-C (3:F5) : F5[X]) :=
  binomial_irreducible n 3 (Or.inr rfl)

#print axioms residue_degree
#print axioms quotient_degree_lower
#print axioms binomial_irreducible
#print axioms two_binomial_irreducible
#print axioms three_binomial_irreducible
end
end ATG.FivePowerQuotient
