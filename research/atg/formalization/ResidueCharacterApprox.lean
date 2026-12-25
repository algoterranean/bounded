import PrimeCharacterField
import CentralBinomialBounds
import BooleanCharacterError

/-! Exact finite weighted combination of all q residue-indicator
approximants. Coefficients are mapped into the actual finite extension
containing the prime character; no degree increase, errors union.
-/
namespace ATG.ResidueCharacterApprox
open MvPolynomial BigOperators ATG.BooleanTensorLower
open ATG.PrimeCharacterField ATG.CentralBinomialBounds
set_option maxHeartbeats 500000
noncomputable section

variable (p q : Nat) [Fact p.Prime] [Fact q.Prime]
variable {I : Type*} [Fintype I] [DecidableEq I]

def weight (x : I→Bool) : Nat := (Finset.univ.filter (fun i=>x i=true)).card

def residue (x : I→Bool) : Fin q :=
  ⟨weight x % q,Nat.mod_lt _ (Fact.out : q.Prime).pos⟩

def indicator (j : Fin q) (x : I→Bool) : ZMod p :=
  if residue q x=j then 1 else 0

omit [DecidableEq I] in
theorem character_weight (x : I→Bool) :
    charProduct (w p q) Finset.univ x = (w p q)^(weight x) := by
  classical
  unfold charProduct weight
  rw [← Finset.prod_filter]
  exact Finset.prod_const _

def combined (P : Fin q → MvPolynomial I (ZMod p)) : MvPolynomial I (K p q) :=
  ∑ j : Fin q, C ((w p q)^j.val) * map (algebraMap (ZMod p) (K p q)) (P j)

omit [Fintype I] [DecidableEq I] in
theorem combined_degree (P : Fin q → MvPolynomial I (ZMod p)) (d : Nat)
    (hd : ∀ j,(P j).totalDegree≤d) :
    (combined p q P).totalDegree≤d := by
  unfold combined
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C,zero_add]
  have hm : (map (algebraMap (ZMod p) (K p q)) (P j)).totalDegree ≤ (P j).totalDegree := by
    unfold MvPolynomial.totalDegree
    exact Finset.sup_mono (support_map_subset _ _)
  exact hm.trans (hd j)

def indicatorErrors (P : Fin q → MvPolynomial I (ZMod p)) (j : Fin q) :
    Finset (I→Bool) := by
  classical
  exact Finset.univ.filter (fun x=> evalBool (P j) x≠indicator p q j x)

theorem cast_eval (P : MvPolynomial I (ZMod p)) (x : I→Bool) :
    evalBool (map (algebraMap (ZMod p) (K p q)) P) x =
      algebraMap (ZMod p) (K p q) (evalBool P x) := by
  unfold evalBool
  rw [map_eval]
  have he : bitVec (K:=K p q) x = algebraMap (ZMod p) (K p q) ∘ bitVec (K:=ZMod p) x := by
    funext i
    simp only [Function.comp_apply,bitVec]
    split <;> simp
  rw [he]

theorem combined_good (hpq : p≠q) (P : Fin q → MvPolynomial I (ZMod p))
    (x : I→Bool) (h : ∀ j,evalBool (P j) x=indicator p q j x) :
    evalBool (combined p q P) x=charProduct (w p q) Finset.univ x := by
  classical
  unfold combined
  change eval (bitVec x) _ = _
  rw [map_sum]
  simp only [map_mul,eval_C]
  have he : (∑ j : Fin q, (w p q)^j.val *
      eval (bitVec x) (map (algebraMap (ZMod p) (K p q)) (P j))) =
      (w p q)^(residue q x).val := by
    apply Eq.trans (Finset.sum_eq_single_of_mem (residue q x) (Finset.mem_univ _) ?_)
    · change (w p q)^(residue q x).val *
          evalBool (map (algebraMap (ZMod p) (K p q)) (P (residue q x))) x = _
      rw [cast_eval,h]
      simp [indicator]
    · intro j hj hne
      change (w p q)^j.val *
          evalBool (map (algebraMap (ZMod p) (K p q)) (P j)) x=0
      rw [cast_eval,h]
      simp [indicator,Ne.symm hne]
  rw [he,character_weight p q]
  exact root_reduce p q hpq (weight x)

theorem combined_errors (hpq : p≠q) (P : Fin q → MvPolynomial I (ZMod p)) :
    (errorSet (w p q) (combined p q P)).card≤∑ j, (indicatorErrors p q P j).card := by
  classical
  apply (Finset.card_le_card (t:=Finset.univ.biUnion (indicatorErrors p q P)) ?_).trans
    Finset.card_biUnion_le
  intro x hx
  by_contra hn
  have hh : ∀ j,evalBool (P j) x=indicator p q j x := by
    intro j
    by_contra he
    exact hn (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,by simp [indicatorErrors,he]⟩)
  exact (errorSet_mem _ _ _).mp hx (combined_good p q hpq P x hh)

theorem incompatible_indicator_approximants (hpq : p≠q)
    (P : Fin q → MvPolynomial I (ZMod p)) (d s : Nat)
    (hd : ∀ j,(P j).totalDegree≤d) (hgap : d+s+s<Fintype.card I) :
    tailDim (Fintype.card I) s ≤ ∑ j,(indicatorErrors p q P j).card := by
  have hl := character_error_card (w p q) (root_nonzero p q) (root_ne_one p q hpq)
    (combined p q P) d s (combined_degree p q P d hd) hgap
  rw [lowIndex_card] at hl
  exact hl.trans (combined_errors p q hpq P)

theorem incompatible_small_error (hpq : p≠q)
    (P : Fin q → MvPolynomial I (ZMod p)) (d s : Nat)
    (hd : ∀ j,(P j).totalDegree≤d) (hgap : d+s+s<Fintype.card I)
    (hwidth : 16*(Fintype.card I-2*s-1)^2≤Fintype.card I/2+1) :
    3*2^(Fintype.card I) ≤ 8*(∑ j,(indicatorErrors p q P j).card) := by
  have hs : 2*s+1≤Fintype.card I := by omega
  exact (tail_three_eighths _ _ hs hwidth).trans
    (Nat.mul_le_mul_left 8 (incompatible_indicator_approximants p q hpq P d s hd hgap))

#print axioms character_weight
#print axioms combined_degree
#print axioms cast_eval
#print axioms combined_good
#print axioms combined_errors
#print axioms incompatible_indicator_approximants
#print axioms incompatible_small_error
end
end ATG.ResidueCharacterApprox
