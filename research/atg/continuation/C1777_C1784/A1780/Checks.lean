import Std
namespace A1780
theorem phase_descent (i j : Nat) (h : j<i) : j+1≤i := by omega
theorem primary_no_return (i : Nat) (h : 0<i) : ¬ i≤0 := by omega

theorem finite_key_safety {F W S : Type} (keys : List Nat)
    (A : Nat → F → S → Prop) (Val : F → W → Prop)
    (safe : ∀ i ∈ keys, ∀ f s w, A i f s → Val f w → False) :
    ∀ f w, (∃ i ∈ keys, ∃ s, A i f s) → Val f w → False := by
  intro f w ha hv
  obtain ⟨i,hi,s,hs⟩ := ha
  exact safe i hi f s w hs hv

theorem finite_key_cover {F S : Type} (keys : List Nat)
    (A : Nat → F → S → Prop) (Neg : F → Prop)
    (cover : ∀ f, Neg f → ∃ i ∈ keys, ∃ s, A i f s) :
    ∀ f, Neg f → ∃ i ∈ keys, ∃ s, A i f s := cover

theorem monotone_prefix (i j n : Nat) (h₁ : i≤j) (h₂ : j≤n) : i≤n := by omega
end A1780
