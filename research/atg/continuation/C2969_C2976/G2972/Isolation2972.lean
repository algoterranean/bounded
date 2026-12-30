import Std
namespace ATG.Isolation2972

-- Deterministic gate encodings do not introduce new multiplicities.
theorem unique_full {X Z : Type} (Rel : X → Z → Prop)
    (uniqueX : ∀ x y z t, Rel x z → Rel y t → x = y)
    (uniqueAux : ∀ x z t, Rel x z → Rel x t → z = t)
    (a b : X × Z) (ha : Rel a.1 a.2) (hb : Rel b.1 b.2) : a = b := by
  have he := uniqueX _ _ _ _ ha hb
  cases a with
  | mk x z =>
    cases b with
    | mk y t =>
      dsimp at he ha hb
      subst y
      rw [uniqueAux x z t ha hb]

-- Good isolated instances become successful inversion attempts under the
-- actual witness extraction guarantee; no test for uniqueness required.
theorem success_on_good {Y W : Type} (Isolated Cheap : Y → Prop)
    (attempt : Y → Option W) (verify : Y → W → Prop)
    (extract : ∀ y, Isolated y → Cheap y →
      ∃ w, attempt y = some w ∧ verify y w)
    (y : Y) (hi : Isolated y) (hc : Cheap y) :
    ∃ w, attempt y = some w ∧ verify y w :=
  extract y hi hc

-- Integer cross-multiplied form of the conditional probability estimate.
-- Total ≤ C * isolated, good ≤ success => good/isolated ≤ C*success/total.
theorem conditional_count (total isolated good success C : Nat)
    (mass : total ≤ C * isolated) (subset : good ≤ success) :
    good * total ≤ C * success * isolated := by
  have h := Nat.mul_le_mul subset mass
  simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

-- Union bound counting underlying the affine isolation lower bound.
-- For pairwise independent hash maps, per-x surviving maps ≥ H -
-- (S-1)J, where the one-point count H equals 2*k*J here.
theorem isolation_arithmetic (S k J : Nat) (hs : S≤k) :
    k*J ≤ (2*k)*J - (S-1)*J := by
  have h : (S-1)*J ≤ k*J := Nat.mul_le_mul_right J (by omega)
  have hh : (2*k)*J = k*J+k*J := by
    rw [Nat.mul_comm 2 k,Nat.mul_two,Nat.add_mul]
  omega

#print axioms unique_full
#print axioms success_on_good
#print axioms conditional_count
#print axioms isolation_arithmetic
end ATG.Isolation2972
