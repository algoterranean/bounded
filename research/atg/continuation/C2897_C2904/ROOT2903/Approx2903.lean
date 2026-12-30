import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
namespace ATG.Approx2903

-- Correct outside a promise gap, arbitrary inside. A maximum
-- accepted grid point lies within two gap widths.
theorem gridApprox (p q lo e : ℚ)
    (he : 0 ≤ e) (hl : p-2*e ≤ lo) (hmax : lo ≤ q)
    (hhi : q ≤ p+e) : |q-p| ≤ 2*e := by
  rw [abs_le]
  constructor <;> linarith

theorem selectChild (a b aa bb e : ℚ)
    (ha : |aa-a| ≤ e) (hb : |bb-b| ≤ e)
    (chosen : bb ≤ aa) : (a+b)/2 - 2*e ≤ a := by
  rw [abs_le] at ha hb
  linarith [ha.1,ha.2,hb.1,hb.2]

theorem selectChildOther (a b aa bb e : ℚ)
    (ha : |aa-a| ≤ e) (hb : |bb-b| ≤ e)
    (chosen : aa ≤ bb) : (a+b)/2 - 2*e ≤ b := by
  have hh := selectChild b a bb aa e hb ha chosen
  linarith

-- Conditional success probabilities along a selected random tape prefix.
theorem greedyBound (p : Nat → ℚ) (e : ℚ)
    (step : ∀ i, p i - 2*e ≤ p (i+1)) (m : Nat) :
    p 0 - 2*e*m ≤ p m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    linarith [step m,ih]

theorem terminalSuccess (p : Nat → ℚ) (e : ℚ) (m : Nat)
    (hroot : (1:ℚ)/2 ≤ p 0) (he : 2*e*m ≤ (1:ℚ)/4)
    (step : ∀ i, p i - 2*e ≤ p (i+1))
    (leaf : p m=0 ∨ p m=1) : p m=1 := by
  have h := greedyBound p e step m
  rcases leaf with h0|h1
  · linarith
  · exact h1

#print axioms gridApprox
#print axioms selectChild
#print axioms selectChildOther
#print axioms greedyBound
#print axioms terminalSuccess
end ATG.Approx2903
