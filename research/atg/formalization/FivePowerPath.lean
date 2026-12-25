import FivePowerQuotient
import BilinearPath

/-! Exact all-field path geometry from PI1016 and actual finite-field degree
bound. This provides both a concrete minimum-degree witness field and
necessity for every actual finite characteristic-five coordinate field.
Literal old-language coefficient/field verifier and cut contra-model
remain separate. -/
namespace ATG.FivePowerPath
open ATG.BilinearPath ATG.FivePowerDegree ATG.FivePowerQuotient
open Polynomial
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The actual pure binary projective point relation for n+1 blocks, with
final primitive choice 2 or 3. -/
def PathPoint (K : Type*) [Field K] (n : Nat) : Prop :=
  ∃ x : Nat → Line K, ∃ y : Nat → Plane K, ∃ z : Line K,
      (∀ i≤n, Link (x i) (y i)) ∧
      (∀ i<n, Bridge (y i) (x (i+1))) ∧
      ((y n).w0-2*(y n).w2)*z.u=0 ∧
      ((y n).w0-3*(y n).w2)*z.v=0

theorem characteristic_five_constants (K : Type*) [Field K] [CharP K 5] :
    (2:K)≠0 ∧ (3:K)≠0 ∧ (2:K)≠3 := by
  constructor
  · intro h
    exact (by decide : ¬(5:Nat)∣2) ((CharP.cast_eq_zero_iff K 5 2).mp h)
  constructor
  · intro h
    exact (by decide : ¬(5:Nat)∣3) ((CharP.cast_eq_zero_iff K 5 3).mp h)
  · intro h
    have h' : (1:K)=0 := by
      calc
        (1:K) = 3-2 := by ring
        _ = 0 := by rw [h,sub_self]
    exact one_ne_zero h'

theorem path_root_iff (K : Type*) [Field K] [CharP K 5] (n : Nat) :
    PathPoint K n ↔ ∃ r : K, r^(2^(n+1))=2 ∨ r^(2^(n+1))=3 := by
  obtain ⟨h2,h3,h23⟩ := characteristic_five_constants K
  exact pure_binary_path_exists_iff n 2 3 h2 h3 h23

theorem path_degree_divisibility (K : Type*) [Field K] [CharP K 5] [Fintype K]
    (n d : Nat) (hc : Fintype.card K = 5^d) (h : PathPoint K n) :
    2^(n+1) ∣ d := by
  obtain ⟨r,hr|hr⟩ := (path_root_iff K n).mp h
  · exact two_root_degree_dvd (n+1) d hc hr
  · exact three_root_degree_dvd (n+1) d hc hr

theorem path_degree_lower (K : Type*) [Field K] [CharP K 5] [Fintype K]
    (n d : Nat) (hc : Fintype.card K = 5^d) (hd : 0<d) (h : PathPoint K n) :
    2^(n+1) ≤ d :=
  Nat.le_of_dvd hd (path_degree_divisibility K n d hc h)

/-- The actual minimal-degree field from the monic irreducible binomial. -/
def polynomial (n : Nat) : F5[X] := X^(2^(n+1))-C 2

abbrev WitnessField (n : Nat) := AdjoinRoot (polynomial n)

instance binomialFact (n : Nat) : Fact (Irreducible (polynomial n)) :=
  ⟨two_binomial_irreducible (n+1)⟩

instance witnessField (n : Nat) : Field (WitnessField n) := AdjoinRoot.instField

instance witnessChar (n : Nat) : CharP (WitnessField n) 5 :=
  charP_of_injective_algebraMap (algebraMap F5 (WitnessField n)).injective 5

theorem polynomial_nonzero (n : Nat) : polynomial n ≠ 0 :=
  (binomialFact n).out.ne_zero

def witnessBasis (n : Nat) := AdjoinRoot.powerBasis (polynomial_nonzero n)

instance witnessFintype (n : Nat) : Fintype (WitnessField n) :=
  Fintype.ofEquiv _ (witnessBasis n).basis.equivFun.toEquiv.symm

theorem witness_card (n : Nat) : Fintype.card (WitnessField n) = 5^(2^(n+1)) := by
  rw [Module.card_fintype (witnessBasis n).basis,ZMod.card,Fintype.card_fin]
  change 5^(polynomial n).natDegree=5^(2^(n+1))
  rw [polynomial,natDegree_X_pow_sub_C]

theorem witness_binomial_root (n : Nat) :
    (AdjoinRoot.root (polynomial n))^(2^(n+1)) = (2 : WitnessField n) := by
  have hz : AdjoinRoot.mk (polynomial n) (polynomial n)=0 := (AdjoinRoot.mk_eq_zero).mpr dvd_rfl
  change AdjoinRoot.mk (polynomial n) (X^(2^(n+1))-C (2:F5))=0 at hz
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_ofNat] at hz
  exact sub_eq_zero.mp hz

theorem witness_point (n : Nat) : PathPoint (WitnessField n) n :=
  (path_root_iff (WitnessField n) n).mpr
    ⟨AdjoinRoot.root (polynomial n),Or.inl (witness_binomial_root n)⟩

#print axioms characteristic_five_constants
#print axioms path_root_iff
#print axioms path_degree_divisibility
#print axioms path_degree_lower
#print axioms polynomial_nonzero
#print axioms witness_card
#print axioms witness_binomial_root
#print axioms witness_point
end
end ATG.FivePowerPath
