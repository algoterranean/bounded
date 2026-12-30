import Std
namespace ATG.Collection3015

-- Accepted replies for one deterministic native code/input have a unique elapsed.
-- Only bounds on replies to the dummy challenge are needed.
theorem all_elapsed_from_dummy {F W Z : Type}
    (Legal : F → Prop) (Q : F → W → Z → Prop)
    (elapsed : Z → Nat) (dummy : W)
    (unique : ∀ f w v z z', Q f w z → Q f v z' → elapsed z = elapsed z')
    (B : Nat)
    (collect : ∀ f, Legal f → ∃ z, Q f dummy z ∧ elapsed z ≤ B) :
    ∀ f w z, Legal f → Q f w z → elapsed z ≤ B := by
  intro f w z hf hz
  obtain ⟨z',hz',hb⟩ := collect f hf
  rwa [unique f w dummy z z' hz hz']

theorem clipped_uniform {F W Z : Type}
    (Legal : F → Prop) (Q : F → W → Z → Prop)
    (elapsed : Z → Nat) (dummy : W)
    (unique : ∀ f w v z z', Q f w z → Q f v z' → elapsed z = elapsed z')
    (B cap : Nat)
    (collect : ∀ f, Legal f → ∃ z, Q f dummy z ∧ elapsed z ≤ B)
    (clock : ∀ f w z, Legal f → Q f w z → elapsed z ≤ cap) :
    ∀ f w z, Legal f → Q f w z → elapsed z ≤ min B cap := by
  intro f w z hf hz
  exact Nat.le_min.mpr ⟨all_elapsed_from_dummy Legal Q elapsed dummy unique B collect f w z hf hz,
      clock f w z hf hz⟩

-- Failure of even the dummy elapsed collection is actual cofinality in times.
theorem no_uniform_bound {F W Z : Type}
    (Legal : F → Prop) (Q : F → W → Z → Prop) (t : Z → Nat) (dummy : W)
    (total : ∀ f, Legal f → ∃ z, Q f dummy z)
    (noCollect : ¬ ∃ B, ∀ f, Legal f → ∃ z, Q f dummy z ∧ t z ≤ B) :
    ∀ B, ∃ f z, Legal f ∧ Q f dummy z ∧ B < t z := by
  classical
  intro B
  by_cases h : ∃ f z, Legal f ∧ Q f dummy z ∧ B < t z
  · exact h
  · exfalso
    apply noCollect
    refine ⟨B,?_⟩
    intro f hf
    obtain ⟨z,hz⟩ := total f hf
    have hn : ¬ B < t z := fun hgt => h ⟨f,z,hf,hz,hgt⟩
    exact ⟨z,hz,Nat.le_of_not_gt hn⟩

-- Numerical clip, in the standard explicit physical horizon implementation.
theorem cap_clip (B n d t : Nat) (ht : t ≤ B) (hc : t ≤ (n+2)^d) :
    t ≤ min B ((n+2)^d) := Nat.le_min.mpr ⟨ht,hc⟩

theorem code_cap (N M d c T : Nat)
    (hm : M+2 ≤ (N+2)^c) (ht : T ≤ (M+2)^d) :
    T ≤ (N+2)^(c*d) := by
  exact Nat.le_trans ht (by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hm d)

#print axioms all_elapsed_from_dummy
#print axioms clipped_uniform
#print axioms no_uniform_bound
#print axioms cap_clip
#print axioms code_cap
end ATG.Collection3015
