import Std
namespace ROOT1447

def delta (b c : Bool) : Nat := Nat.gcd (if b then 18 else 36) (if c then 12 else 36)

theorem delta_formula (b c : Bool) :
    delta b c = 36 / ((if b then 2 else 1)*(if c then 3 else 1)) := by
  revert b c
  decide

theorem neutral_iff (b c : Bool) : delta b c = 36 ↔ b = false ∧ c = false := by
  revert b c
  decide

theorem exclusive_budget (b c : Bool) (h : !(b && c)) :
    (if b then 1 else 0 : Nat) + (if c then 1 else 0) ≤ 1 := by
  revert b c
  decide

-- Exact ratios (1+1/2)/(1+1/4) and (1+1/3)/(1+1/9),
-- checked via natural cross-multiplication, not floating point.
theorem two_ratio : 3*4*5 = 2*5*6 := by decide

theorem three_ratio : 4*9*5 = 3*10*6 := by decide

-- Source soundness + neutral exclusion would give complete negative witnesses.
theorem coverage_implies_neg {A H : Type} (S : A → Prop) (C : A → H → Prop)
    (sound : ∀ a h, C a h → ¬ S a)
    (coverage : ∀ a, S a ∨ ∃ h, C a h) :
    ∀ a, ¬ S a ↔ ∃ h, C a h := by
  intro a
  constructor
  · intro h
    cases coverage a with
    | inl hs => exact False.elim (h hs)
    | inr hc => exact hc
  · rintro ⟨h,hc⟩
    exact sound a h hc

#print axioms delta_formula
#print axioms neutral_iff
#print axioms exclusive_budget
#print axioms two_ratio
#print axioms three_ratio
#print axioms coverage_implies_neg
end ROOT1447
