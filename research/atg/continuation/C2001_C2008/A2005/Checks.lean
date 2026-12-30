import Std
namespace A2005
theorem reflectSafe {F W C R : Type} (positive : F → W → Prop) (accepted : F → C → Prop)
    (bad : R → Prop) (lift : F → W → C → R)
    (hlift : ∀ f w c, positive f w → accepted f c → bad (lift f w c))
    (sound : ∀ r, ¬ bad r) :
    ∀ f c, accepted f c → ∀ w, ¬ positive f w := by
  intro f c hc w hw
  exact sound _ (hlift f w c hw hc)

theorem wrapperComplete {F C P : Type} (vCheck : F → C → Prop) (reflect : P → Prop)
    (wrapper : F → C → P → Prop)
    (build : ∀ f c p, vCheck f c → reflect p → wrapper f c p)
    (f : F) (c : C) (p : P) (hv : vCheck f c) (hr : reflect p) : wrapper f c p :=
  build f c p hv hr

theorem maskNegative {α : Type} (S neg sat : α → Prop)
    (outside : ∀ n, ¬ S n → sat n) (exclusive : ∀ n, sat n → ¬ neg n)
    (n : α) (hn : neg n) : S n := by
  classical
  by_cases hs : S n
  · exact hs
  · exact False.elim (exclusive n (outside n hs) hn)

theorem clockCap (len m n k a : Nat)
    (h₁ : len ≤ m^k) (h₂ : m ≤ n^a) : len ≤ n^(a*k) := by
  calc len ≤ m^k := h₁
       _ ≤ (n^a)^k := Nat.pow_le_pow_left h₂ k
       _ = n^(a*k) := (Nat.pow_mul n a k).symm

theorem wrongAdvice (bit sat neg : Bool) (diag : sat = bit)
    (correct : neg = !sat) : neg ≠ bit := by cases bit <;> simp_all
#print axioms reflectSafe
#print axioms maskNegative
#print axioms clockCap
end A2005
