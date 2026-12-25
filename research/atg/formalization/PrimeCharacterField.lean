import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Ring.GeomSum

/-! Actual finite extension of F_p containing a primitive q-th root of
unity for distinct primes p,q. Use an irreducible factor of the explicit
geometric-sum polynomial, avoiding a primitive-root existence oracle. -/
namespace ATG.PrimeCharacterField
open Polynomial BigOperators
noncomputable section

variable (p q : Nat) [Fact p.Prime] [Fact q.Prime]

def geom : (ZMod p)[X] := ∑ i ∈ Finset.range q, X^i

omit [Fact q.Prime] in
theorem geom_identity : geom p q * (X-1) = (X^q-1 : (ZMod p)[X]) :=
  geom_sum_mul _ _

theorem geom_degree : (geom p q).natDegree=q-1 := by
  have h := congrArg natDegree (geom_identity p q)
  have hX : (X-1 : (ZMod p)[X])≠0 := by simpa only [C_1] using X_sub_C_ne_zero (1:ZMod p)
  have hf : (geom p q)≠0 := by
    intro h0
    have hq : (X^q-1 : (ZMod p)[X]).natDegree=q := by simpa only [C_1] using (natDegree_X_pow_sub_C (n:=q) (r:=(1:ZMod p)))
    rw [h0,zero_mul,natDegree_zero,hq] at h
    exact (Fact.out : q.Prime).ne_zero h.symm
  rw [natDegree_mul hf hX, ← C_1, natDegree_X_sub_C, natDegree_X_pow_sub_C] at h
  omega

theorem geom_factor_exists : ∃ g : (ZMod p)[X], Irreducible g ∧ g∣geom p q := by
  apply exists_irreducible_of_natDegree_pos
  rw [geom_degree]
  have h := (Fact.out : q.Prime).two_le
  omega

def factor : (ZMod p)[X] := Classical.choose (geom_factor_exists p q)

theorem factor_irreducible : Irreducible (factor p q) :=
  (Classical.choose_spec (geom_factor_exists p q)).1

theorem factor_dvd : factor p q ∣ geom p q :=
  (Classical.choose_spec (geom_factor_exists p q)).2

theorem factor_degree : 0<(factor p q).natDegree ∧ (factor p q).natDegree≤q-1 := by
  refine ⟨(factor_irreducible p q).natDegree_pos,?_⟩
  rw [←geom_degree p q]
  apply natDegree_le_of_dvd (factor_dvd p q)
  intro hz
  have hd := geom_degree p q
  rw [hz,natDegree_zero] at hd
  have h := (Fact.out : q.Prime).two_le
  omega

abbrev K := AdjoinRoot (factor p q)

instance factorFact : Fact (Irreducible (factor p q)) := ⟨factor_irreducible p q⟩
instance field : Field (K p q) := AdjoinRoot.instField
instance charP : CharP (K p q) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (K p q)).injective p

def basis := AdjoinRoot.powerBasis (factor_irreducible p q).ne_zero

instance finiteType : Fintype (K p q) :=
  Fintype.ofEquiv _ (basis p q).basis.equivFun.toEquiv.symm

def w : K p q := AdjoinRoot.root (factor p q)

theorem card_field : Fintype.card (K p q)=p^(factor p q).natDegree := by
  rw [Module.card_fintype (basis p q).basis,ZMod.card,Fintype.card_fin]
  rfl

theorem root_geom : (∑ i ∈ Finset.range q, (w p q)^i)=0 := by
  have h : AdjoinRoot.mk (factor p q) (geom p q)=0 :=
    AdjoinRoot.mk_eq_zero.mpr (factor_dvd p q)
  simp [geom,map_sum,map_pow,AdjoinRoot.mk_X,w] at h ⊢
  exact h

theorem root_pow : (w p q)^q=1 := by
  have h := geom_sum_mul (w p q) q
  rw [root_geom p q,zero_mul] at h
  exact sub_eq_zero.mp h.symm

theorem root_ne_one (hpq : p≠q) : w p q≠1 := by
  intro he
  have h := root_geom p q
  rw [he] at h
  simp at h
  exact hpq ((Nat.Prime.dvd_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime).ne_one).mp
    ((CharP.cast_eq_zero_iff (K p q) p q).mp h)).symm

theorem root_nonzero : w p q≠0 := by
  intro h
  have hw := root_pow p q
  rw [h,zero_pow (Fact.out : q.Prime).ne_zero] at hw
  exact zero_ne_one hw

theorem root_order (hpq : p≠q) : orderOf (w p q)=q :=
  orderOf_eq_prime (root_pow p q) (root_ne_one p q hpq)

theorem root_reduce (hpq : p≠q) (n : Nat) : (w p q)^(n%q)=(w p q)^n := by
  simpa only [root_order p q hpq] using pow_mod_orderOf (w p q) n

theorem residue_character_eq (hpq : p≠q) (n j : Nat) (hj : j<q) :
    (w p q)^n=(w p q)^j ↔ n%q=j := by
  rw [←root_reduce p q hpq n]
  constructor
  · intro he
    have hn := Nat.mod_lt n (Fact.out : q.Prime).pos
    have ha : n%q < orderOf (w p q) := by rwa [root_order p q hpq]
    have hb : j < orderOf (w p q) := by rwa [root_order p q hpq]
    exact pow_injOn_Iio_orderOf (x:=w p q) ha hb he
  · intro h; rw [h]

#print axioms geom_identity
#print axioms geom_degree
#print axioms geom_factor_exists
#print axioms factor_irreducible
#print axioms factor_dvd
#print axioms factor_degree
#print axioms card_field
#print axioms root_geom
#print axioms root_pow
#print axioms root_ne_one
#print axioms root_nonzero
#print axioms root_order
#print axioms root_reduce
#print axioms residue_character_eq
end
end ATG.PrimeCharacterField
