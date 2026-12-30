import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
open scoped BigOperators
namespace ATG.Weighted2622

/-- An actual vector of public weights admits a single common nonempty
zero-sum Boolean mask once it exceeds the binary dimension budget. -/
theorem common_zero_mask {F : Type} [AddCommGroup F] [Fintype F]
    (hneg : ∀ x : F, -x=x) {n k : Nat}
    (z : Fin k → Fin n → F)
    (hcard : Fintype.card (Fin k → F) < Fintype.card (Fin n → Bool)) :
    ∃ b : Fin n → Bool, (∃ i,b i=true) ∧
      ∀ j, (∑ i, if b i then z j i else 0)=0 := by
  classical
  let s : (Fin n → Bool) → (Fin k → F) := fun b j => ∑ i, if b i then z j i else 0
  obtain ⟨a,b,hab,he⟩:=Fintype.exists_ne_map_eq_of_card_lt s hcard
  refine ⟨fun i => a i != b i, ?_, ?_⟩
  · by_contra! h
    apply hab
    funext i
    have hi:=h i
    cases ha:a i <;> cases hb:b i <;> simp_all
  · intro j
    have hh := congrFun he j
    change (∑ i, if a i then z j i else 0) = (∑ i, if b i then z j i else 0) at hh
    calc
      (∑ i, if a i != b i then z j i else 0) =
          ∑ i, ((if a i then z j i else 0)-(if b i then z j i else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        cases ha:a i <;> cases hb:b i <;> simp [ha,hb,hneg]
      _ = 0 := by rw [Finset.sum_sub_distrib,hh,sub_self]

theorem card_budget {F : Type} [AddCommGroup F] [Fintype F]
    (hneg : ∀ x : F,-x=x) {n k l : Nat}
    (hc : Fintype.card F = 2^l) (hn : k*l<n)
    (z : Fin k → Fin n → F) :
    ∃ b : Fin n → Bool, (∃ i,b i=true) ∧
      ∀ j, (∑ i, if b i then z j i else 0)=0 := by
  apply common_zero_mask hneg z
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_bool,hc,←pow_mul,Nat.mul_comm l k]
  exact Nat.pow_lt_pow_right (by decide) hn

/-- Weight product on a genuine one-hot witness is its single weight. -/
theorem onehot_weight {F : Type} [CommMonoid F] {n : Nat}
    (z : Fin n → F) (j : Fin n) :
    ∏ i, (if i=j then z i else 1) = z j := by
  classical
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- For the exact-one native CNF with enabled indices, the accepted
assignment support has one member per allowed singleton and no more.
The weighted sum (over these exact assignments) equals the mask sum. -/
theorem weighted_enabled {F : Type} [CommSemiring F] {n : Nat}
    (z : Fin n → F) (b : Fin n → Bool) :
    (∑ j, if b j then (∏ i, if i=j then z i else 1) else 0)
      = ∑ j, if b j then z j else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro j _
  rw [onehot_weight]

/-- The multilinear weighted witness polynomial has a 0/1
coefficient indexed by the actual assignment; no cardinal cancellation
can kill the polynomial itself when some assignment satisfies. -/
theorem bool_coeff_nonzero {F : Type} [Semiring F] [Nontrivial F]
    {W : Type} (valid : W → Bool) (hw : ∃ w,valid w=true) :
    (fun w => if valid w then (1:F) else 0) ≠ fun _ => 0 := by
  obtain ⟨w,hw⟩:=hw
  intro h
  have he:=congrFun h w
  simp [hw] at he

/-- At any off-Boolean earlier prefix, a raw all-pairs exclusion
factor for two suffix ones vanishes. Thus the entire raw clause product
can restrict its suffix sum to zero/one-hot choices. -/
theorem two_suffix_zero {F : Type} [CommRing F] {n : Nat}
    (x : Fin n → F) (pairs : Finset (Fin n × Fin n))
    (i j : Fin n) (hij : (i,j)∈pairs) (hi : x i=1) (hj : x j=1) :
    ∏ a ∈ pairs, (1-x a.1*x a.2) = 0 := by
  apply Finset.prod_eq_zero hij
  simp [hi,hj]

/-- The bit-vector prefix representation of field weights gives the
correct weight factor at actual Boolean witness coordinates. -/
theorem bit_weight {F : Type} [Ring F] (z : F) (b : Bool) :
    1-(if b then 1 else 0)+(if b then 1 else 0)*z = (if b then z else 1) := by
  cases b <;> simp

#print axioms common_zero_mask
#print axioms card_budget
#print axioms onehot_weight
#print axioms weighted_enabled
#print axioms bool_coeff_nonzero
#print axioms two_suffix_zero
#print axioms bit_weight
end ATG.Weighted2622
