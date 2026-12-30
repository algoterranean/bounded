import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Finset.Powerset
import Lean.Elab.Tactic.Omega
open scoped BigOperators
namespace DividedTensor2607

/-- Increasing q-tuples are q-element subsets: exactly the binomial
coefficient, not the ordered-distinct count with a nonunit q! factor. -/
theorem support_count {α : Type} (S : Finset α) (q : Nat) :
    (S.powersetCard q).card = S.card.choose q := by
  exact Finset.card_powersetCard q S

/-- The q=p^j increasing-tuple contraction reads the j-th p-adic
digit of the witness count at precision just one. -/
theorem divided_digit (p : Nat) [hp : Fact p.Prime] (n j : Nat) :
    n.choose (p^j) % p = (n / p^j) % p := by
  have pp : 0 < p := hp.out.pos
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p:=p) (n:=n) (k:=p^(j+1))
    have hk0 : p^(j+1) % p = 0 := by
      rw [pow_succ, Nat.mul_mod_left]
    have hk1 : p^(j+1) / p = p^j := by
      rw [pow_succ, Nat.mul_div_cancel _ pp]
    rw [hk0, hk1, Nat.choose_zero_right, one_mul] at h
    change n.choose (p^(j+1)) % p = (n / p).choose (p^j) % p at h
    rw [h, ih, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm p]

#print axioms support_count
#print axioms divided_digit
end DividedTensor2607
