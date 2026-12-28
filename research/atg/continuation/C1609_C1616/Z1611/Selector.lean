import Std
namespace CycleZ1611
theorem or_guard_reflect
    (A C D : Prop) (hAC : ¬ (A ∧ C))
    (h : A ∨ C → A ∨ D) :
    C → D := by
  intro hc
  cases h (Or.inr hc) with
  | inl ha => exact False.elim (hAC ⟨ha,hc⟩)
  | inr hd => exact hd
theorem or_guard_lift (A C D : Prop) (h : C → D) :
    A ∨ C → A ∨ D := by
  intro h'
  cases h' with
  | inl ha => exact Or.inl ha
  | inr hc => exact Or.inr (h hc)
theorem index_iff (A C D : Prop) (hAC : ¬ (A ∧ C)) :
    (A ∨ C → A ∨ D) ↔ (C → D) :=
  ⟨or_guard_reflect A C D hAC, or_guard_lift A C D⟩
theorem cap_forces_standard_bound (n c k N : Nat) (hn : 2 ≤ n)
    (hb : n^c ≤ N) (hN : N ≤ n^k) : c ≤ k := by
  by_cases h : c ≤ k
  · exact h
  · exfalso
    have hk : k < c := by omega
    have hp := Nat.pow_lt_pow_right (by omega : 1 < n) hk
    omega
theorem exclusive_checker (G B : Prop) (transport : G → B) (hOmit : ¬ B) :
    ¬ G := fun hg => hOmit (transport hg)
theorem min_least {α : Type} (le : α → α → Prop)
    (trans : ∀ x y z, le x y → le y z → le x z)
    (B : Nat → α) (bot : α)
    (cofinal : ∀ g, g ≠ bot → ∃ d, le (B d) g)
    (chain : ∀ c d, c ≤ d → le (B d) (B c))
    (c : Nat) (stable : ∀ d, c ≤ d → le (B c) (B d)) :
    ∀ g, g ≠ bot → le (B c) g := by
  intro g hg
  obtain ⟨d, hd⟩ := cofinal g hg
  by_cases h : d ≤ c
  · exact trans _ _ _ (chain d c h) hd
  · exact trans _ _ _ (stable d (by omega)) hd
#print axioms or_guard_reflect
#print axioms or_guard_lift
#print axioms index_iff
#print axioms cap_forces_standard_bound
#print axioms exclusive_checker
#print axioms min_least
end CycleZ1611
