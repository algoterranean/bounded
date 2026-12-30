import Std

namespace Hull2783

/-- In one generator hull, every represented element has a name.
The witness of the positive instance can be recovered by ignoring the
input and evaluating its own name. A concrete universal search is used
externally to enumerate such programs. -/
theorem pair_names_replay {I X W : Type} (f : I → X) (g : I → W)
    (R : X → W → Prop) (i : I) (valid : R (f i) (g i)) :
    ∃ p : X → W, R (f i) (p (f i)) := ⟨fun _ => g i,valid⟩

/-- Cap recurrence witness never needs to materialize its full numeric B.
Every actual capped row's one-hot width is elapsed+1. -/
def cappedBits (d elapsed : Nat) : Nat := (d+1)*(elapsed+1)+1

theorem cap_polynomial_bound (m d elapsed p q : Nat)
    (hd : d+1 ≤ (m+2)^p) (ht : elapsed+1 ≤ (m+2)^q) :
    cappedBits d elapsed ≤ (m+2)^(p+q)+1 := by
  unfold cappedBits
  have h := Nat.mul_le_mul hd ht
  rw [Nat.pow_add]
  omega

/-- Polynomial-in-scale elapsed time is covered by the internal clock
when ordinary exp dominates that polynomial at a given coordinate. -/
theorem internal_clock_bound (m n elapsed K : Nat)
    (h : elapsed≤m^K) (dom : m^K≤2^(m+1)) :
    elapsed≤(n+2)^(m+1) :=
  Nat.le_trans h (Nat.le_trans dom (Nat.pow_le_pow_left (by omega : 2≤n+2) _))

/-- Logic of a one-generator hull: every represented true pair is handled
by a represented output of the fixed solver. This is a finite predicate
kernel, not a first-order ultrapower formalization. -/
theorem hull_positive {I X W T : Type} (i : I)
    (famsX : (I→X)→Prop) (famsW : (I→W)→Prop) (famsT : (I→T)→Prop)
    (Val : X→W→Prop) (Good : X→T→Prop)
    (construct : ∀ f g, famsX f → famsW g → Val (f i) (g i) →
      ∃ h, famsT h ∧ Good (f i) (h i)) :
    ∀ x a, (∃ f, famsX f ∧ x=f i) → (∃ g, famsW g ∧ a=g i) →
      Val x a → ∃ t, (∃ h, famsT h ∧ t=h i) ∧ Good x t := by
  intro x a hx ha hv
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := ha
  obtain ⟨h,hh,hg'⟩ := construct f g hf hg hv
  exact ⟨h i,⟨h,hh,rfl⟩,hg'⟩

#print axioms pair_names_replay
#print axioms cap_polynomial_bound
#print axioms internal_clock_bound
#print axioms hull_positive
end Hull2783
