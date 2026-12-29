import Std
namespace R1937

theorem branchSound {F W H : Type} (sat : F → W → Prop) (acc : F → H → Prop)
    (found : F → Prop) (safe : ∀ f h w, acc f h → ¬sat f w)
    (complete : ∀ f, (∀ w, ¬sat f w) → ∃ h, acc f h)
    (enumerates : ∀ f, (∃ h, acc f h) ↔ found f) :
    ∀ f, found f ↔ ∀ w, ¬sat f w := by
  intro f
  constructor
  · intro hf w
    obtain ⟨h,hh⟩ := (enumerates f).2 hf
    exact safe f h w hh
  · intro hu
    exact (enumerates f).1 (complete f hu)

theorem prefixStep {W : Type} (val : W → Prop) (right : W → Prop)
    (noLeft : ∀ w, val w → ¬(¬right w))
    (someVal : ∃ w, val w) : ∃ w, val w ∧ right w := by
  obtain ⟨w,hw⟩ := someVal
  classical
  exact ⟨w,hw,Classical.byContradiction (noLeft w hw)⟩

theorem paddedBranch {α : Type} (s : List α) (B : Nat) (dummy : α)
    (h : s.length ≤ B) :
    (s ++ List.replicate (B-s.length) dummy).length = B ∧
      (s ++ List.replicate (B-s.length) dummy).take s.length = s := by
  constructor
  · simp [h]
  · simp

theorem branchCountBound (T B branches : Nat) (ht : B ≤ T) (hb : branches ≤ B) : branches ≤ T := Nat.le_trans hb ht

theorem unaryCarrierNeed (B L : Nat) (h : L < B) : ¬ B ≤ L := Nat.not_le_of_lt h

-- Check guard localization: one carrier family fixed for all x ≤ t suffices.
theorem localPind (A P : Nat → Prop) (t : Nat)
    (equiv : ∀ x, x ≤ t → (A x ↔ P x))
    (base : A 0) (step : ∀ x, A (x / 2) → A x)
    (pind : ((0 > t) ∨ P 0) →
      (∀ x, ((x / 2 > t) ∨ P (x / 2)) → (x > t ∨ P x)) →
      ∀ x, x > t ∨ P x) : A t := by
  have hb : 0 > t ∨ P 0 := Or.inr ((equiv 0 (Nat.zero_le t)).1 base)
  have hs : ∀ x, (x / 2 > t ∨ P (x / 2)) → (x > t ∨ P x) := by
    intro x hx
    by_cases h : x > t
    · exact Or.inl h
    · have hxt : x ≤ t := by omega
      have hh : x / 2 ≤ t := by omega
      rcases hx with hx | hp
      · omega
      · exact Or.inr ((equiv x hxt).1 (step x ((equiv (x/2) hh).2 hp)))
  rcases pind hb hs t with ht | hp
  · omega
  · exact (equiv t (Nat.le_refl t)).2 hp

#print axioms localPind
#print axioms branchSound
#print axioms prefixStep
#print axioms paddedBranch
#print axioms branchCountBound
#print axioms unaryCarrierNeed
end R1937
