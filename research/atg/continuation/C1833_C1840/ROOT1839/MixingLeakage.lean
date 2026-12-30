import Std

namespace MixingLeakage

/-- A decoder labels a retained word with at most one candidate nonce. -/
theorem unique_recovery {Y R : Type} (dec : Y → R) (y : Y) {r s : R}
    (hr : dec y = r) (hs : dec y = s) : r = s := hr.symm.trans hs

/-- When one output word shares one weighted budget, no choice of its starting witness
    can increase that budget beyond the stated uniform likelihood domination. -/
theorem dominated_sum {Y : Type} (xs : List Y) (q mu : Y → Nat) (C : Nat)
    (h : ∀ y, q y ≤ C * mu y) :
    (xs.map q).sum ≤ C * (xs.map mu).sum := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h y) ih

/-- Weighted recovery over a list of outputs; the decoder chooses the nonce per word.
    This permits the adversarial source witness to depend on that nonce. -/
theorem decoder_budget {Y R : Type} (xs : List Y) (dec : Y → R)
    (q : R → Y → Nat) (mu : Y → Nat) (C : Nat)
    (h : ∀ r y, q r y ≤ C * mu y) :
    (xs.map (fun y => q (dec y) y)).sum ≤ C * (xs.map mu).sum := by
  exact dominated_sum xs (fun y => q (dec y) y) mu C (fun y => h (dec y) y)

/-- An independent common distribution is the zero-leakage special case. -/
theorem independent_budget {Y R : Type} (xs : List Y) (dec : Y → R) (mu : Y → Nat) :
    (xs.map (fun y => (fun (_ : R) (z : Y) => mu z) (dec y) y)).sum = (xs.map mu).sum := rfl

#print axioms unique_recovery
#print axioms dominated_sum
#print axioms decoder_budget
#print axioms independent_budget
end MixingLeakage
