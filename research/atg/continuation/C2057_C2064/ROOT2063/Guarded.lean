import Std
namespace Root2063
def FirstValid (F : Type) (V : F → Nat → Prop) (key : Nat → F) (w : Nat → Nat) (i : Nat) : Prop :=
 V (key i) (w i) ∧ ∀ j, j<i → key j=key i → ¬ V (key j) (w j)
theorem invalid_has_no_first {F : Type} {V : F → Nat → Prop} {key : Nat → F} {w : Nat → Nat}
 (i : Nat) (h : ¬V (key i) (w i)) : ¬FirstValid F V key w i := by
  intro g; exact h g.1
theorem first_valid_unique {F : Type} {V : F → Nat → Prop} {key : Nat → F} {w : Nat → Nat}
 (i j : Nat) (a : FirstValid F V key w i) (b : FirstValid F V key w j)
 (same : key i=key j) : i=j := by
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact False.elim (b.2 i h same a.1)
  · exact h
  · exact False.elim (a.2 j h same.symm b.1)
theorem reused_output_valid {F : Type} {V : F → Nat → Prop} {key : Nat → F} {w : Nat → Nat}
 (i j : Nat) (a : FirstValid F V key w i) (same : key i=key j) : V (key j) (w i) := by
  rw [← same]; exact a.1
theorem first_match_recursion_decreases (i j : Nat) (h : j<i) : j+1≤i := by omega
theorem guarded_response {F Z : Type} (V : F → Nat → Prop) (Good : F → Z → Prop)
 (f : F) (w : Nat) (z : Z) (h : ¬V f w ∨ Good f z) : V f w → Good f z := by
  intro v; exact h.elim (fun n => False.elim (n v)) id
theorem no_negative_with_witness {F H W : Type}
 (Val : F → W → Prop) (Yes No : F → H → Prop)
 (search : ∀ f w, Val f w → ∃ h, Yes f h)
 (unique : ∀ f y n, Yes f y → No f n → False)
 (f : F) (n : H) (hn : No f n) : ∀ w, ¬ Val f w := by
  intro w v
  obtain ⟨y, hy⟩ := search f w v
  exact unique f y n hy hn
theorem negative_total_bridge {F H W : Type}
 (Val : F → W → Prop) (Yes No : F → H → Prop)
 (search : ∀ f w, Val f w → ∃ h, Yes f h)
 (negative : ∀ f, (∀ w, ¬Val f w) → ∃ h, No f h)
 (f : F) : ∃ h, Yes f h ∨ No f h := by
  classical
  by_cases hs : ∃ w,Val f w
  · obtain ⟨w, hw⟩ := hs
    obtain ⟨h, hh⟩ := search f w hw
    exact ⟨h, Or.inl hh⟩
  · obtain ⟨h, hh⟩ := negative f (by intro w hw; exact hs ⟨w,hw⟩)
    exact ⟨h, Or.inr hh⟩
theorem carrier_forces_terminal (budget time : Nat) (live : Bool)
 (safe : live=true → time<budget) (paid : budget≤time) : live=false := by
  cases h : live with
  | false => rfl
  | true => exact False.elim (Nat.not_lt_of_ge paid (safe h))
#print axioms invalid_has_no_first
#print axioms first_valid_unique
#print axioms reused_output_valid
#print axioms first_match_recursion_decreases
#print axioms guarded_response
#print axioms no_negative_with_witness
#print axioms negative_total_bridge
#print axioms carrier_forces_terminal
end Root2063
