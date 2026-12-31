import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
namespace ROOT3567
abbrev Sign := Fin 3 → Bool
def oneHot (c : Fin 3) : Sign := fun j => decide (j = c)
theorem oneHot_injective : Function.Injective oneHot := by
  intro a b h
  have ha := congrFun h a
  simp [oneHot] at ha
  exact ha
theorem alternateColor (s : Sign) : ∃ c : Fin 3, oneHot c ≠ s := by
  by_cases h : oneHot 0 = s
  · refine ⟨1, ?_⟩
    intro he
    have h' := oneHot_injective (he.trans h.symm)
    omega
  · exact ⟨0,h⟩
theorem commonColor (s t : Sign) : ∃ c : Fin 3, oneHot c ≠ s ∧ oneHot c ≠ t := by
  by_contra hn
  have hv (c : Fin 3) : oneHot c = s ∨ oneHot c = t := by
    by_cases hs : oneHot c = s
    · exact Or.inl hs
    · right
      by_contra ht
      exact hn ⟨c,hs,ht⟩
  rcases hv 0 with h0|h0 <;> rcases hv 1 with h1|h1 <;> rcases hv 2 with h2|h2
  all_goals first
    | have := oneHot_injective (h0.trans h1.symm); omega
    | have := oneHot_injective (h0.trans h2.symm); omega
    | have := oneHot_injective (h1.trans h2.symm); omega
theorem actualFalseNO (s : Sign) (c : Fin 3)
    (hMismatch : oneHot c ≠ s) (hYes : ∀ j, s j = true → j = c) :
    s c = false := by
  cases h : s c
  · rfl
  · exfalso
    apply hMismatch
    funext j
    by_cases he : j = c
    · subst j; simp [oneHot,h]
    · have no : s j = false := by
        cases h' : s j
        · rfl
        · exact False.elim (he (hYes j h'))
      simp [oneHot,he,no]
def allowed (s : Sign) (c : Fin 3) : Prop := oneHot c ≠ s
theorem acceptDefault (a actual : Fin 3)
    (hs : a = 1) (hKeep : allowed (oneHot 0) a → actual = a) :
    actual = 1 := by
  subst a
  apply hKeep
  intro he
  have h := oneHot_injective he
  omega
theorem rejectNever (actual : Fin 3) (ha : allowed (oneHot 1) actual) :
    actual ≠ 1 := by intro h; subst actual; exact ha rfl
theorem aliasTransfer {k : Nat} (actual defaults : Fin k → Fin 3) (accept : Bool)
    (hAllow : ∀ i, allowed (oneHot (if accept then 0 else 1)) (actual i))
    (hKeep : ∀ i, allowed (oneHot (if accept then 0 else 1)) (defaults i) → actual i = defaults i)
    (hDefault : ∃ i, defaults i = 1) :
    (∃ i, actual i = 1) ↔ accept = true := by
  cases accept
  · simp only [Bool.false_eq_true, if_false, iff_false]
    rintro ⟨i,hi⟩
    exact rejectNever (actual i) (hAllow i) hi
  · simp only [if_true, iff_true]
    obtain ⟨i,hi⟩ := hDefault
    exact ⟨i,acceptDefault (defaults i) (actual i) hi (hKeep i)⟩
theorem aliasUnionGeometric (n : Nat) :
    2^n * 2^(4*n) * 2^n ≤ 3^(4*n) := by
  have h : 64 ≤ (81 : Nat) := by decide
  have hh : 64^n ≤ 81^n := Nat.pow_le_pow_left h n
  convert hh using 1 <;> ring_nf
  · rw [Nat.mul_comm n 6, pow_mul]
    rfl
  · rw [Nat.mul_comm n 4, pow_mul]
    rfl
#print axioms oneHot_injective
#print axioms alternateColor
#print axioms commonColor
#print axioms actualFalseNO
#print axioms acceptDefault
#print axioms rejectNever
#print axioms aliasTransfer
#print axioms aliasUnionGeometric
end ROOT3567
