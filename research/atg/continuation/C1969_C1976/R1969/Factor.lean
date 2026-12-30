import Std
namespace R1969

theorem localStrict (raw : Nat → Bool) (old : Nat → Bool) (group : Nat → Nat)
    (i : Nat) (first : ∀ j, j < i → raw j = old j)
    (lo : raw i = false) (hi : old i = true) :
    (∀ j, j < i → group j = group i → raw j = old j) ∧ raw i = false ∧ old i = true := by
  exact ⟨fun j hj _ => first j hj, lo, hi⟩

theorem lexProjection (raw : Nat → Bool) (newRaw : Nat → Bool)
    (i : Nat) (first : ∀ j, j < i → newRaw j = raw j)
    (hnew : newRaw i = true) (hraw : raw i = false)
    (localNonincrease : ∀ j, newRaw j = true → raw j = false →
      ∃ k, k < j ∧ newRaw k = false ∧ raw k = true) : False := by
  obtain ⟨k,hk,hn,hr⟩ := localNonincrease i hnew hraw
  have he := first k hk
  rw [hn, hr] at he
  contradiction

theorem addStrict (a b c d : Nat) (h1 : a < b) (h2 : c ≤ d) : a+c < b+d := by omega

inductive LeLists : List Nat → List Nat → Prop where
  | nil : LeLists [] []
  | cons {x y : Nat} {xs ys : List Nat} : x ≤ y → LeLists xs ys → LeLists (x::xs) (y::ys)

theorem sumLe (xs ys : List Nat) (h : LeLists xs ys) : xs.sum ≤ ys.sum := by
  induction h with
  | nil => exact Nat.le_refl 0
  | cons hxy htail ih => simp only [List.sum_cons]; exact Nat.add_le_add hxy ih

theorem sumDecrease (xs ys : List Nat) (h : LeLists xs ys)
    (strict : xs ≠ ys) : xs.sum < ys.sum := by
  induction h with
  | nil => exact False.elim (strict rfl)
  | @cons x y xs ys hxy hrest ih =>
    simp only [List.sum_cons]
    by_cases he : x = y
    · subst y
      have hn : xs ≠ ys := fun hsame => strict (by rw [hsame])
      have ht := ih hn
      omega
    · have hh := sumLe xs ys hrest
      omega

theorem ordinalBound (count L : Nat) (h : count ≤ L+1) : count < L+2 := by omega

theorem coupledMeet {W : Type} (valid : W → Prop) (norm : W → W)
    (meet : W → W → W) (normValid : ∀ z, valid z → valid (norm z))
    (closed : ∀ x y, valid x → valid y → valid (meet x y))
    (w z : W) (hw : valid w) (hz : valid z) : valid (meet w (norm z)) :=
  closed w (norm z) hw (normValid z hz)

#print axioms coupledMeet
#print axioms localStrict
#print axioms lexProjection
#print axioms addStrict
#print axioms sumLe
#print axioms sumDecrease
#print axioms ordinalBound
end R1969
