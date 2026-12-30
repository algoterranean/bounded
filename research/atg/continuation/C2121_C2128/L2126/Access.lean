import Std
namespace L2126

-- Restricted advice needs to agree only on requests reachable in the
-- verified restriction. Any deterministic step based on these values
-- therefore receives the same data.
theorem access_agrees {A B : Type} (actual table : A → B)
    (reach : A → Prop) (q : A) (h : reach q)
    (heq : ∀ q, reach q → table q = actual q) :
    table q = actual q := heq q h

theorem transcript_agrees {A B : Type} (actual table : A → B)
    (reach : A → Prop) (qs : List A)
    (hr : ∀ q ∈ qs, reach q)
    (heq : ∀ q, reach q → table q = actual q) :
    qs.map table = qs.map actual := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hq : reach q := hr q (by simp)
    have ht : ∀ v ∈ qs, reach v := by intro v hv; exact hr v (by simp [hv])
    simp [heq q hq, ih ht]

-- Changing only pivot coordinates leaves each tagged expensive read's
-- dependency seed list fixed whenever the dependency set avoids pivots.
theorem dependency_inputs_agree {A : Type} (old new : Nat → A)
    (piv : Nat → Prop) (tag : List Nat)
    (hdis : ∀ i ∈ tag, ¬ piv i)
    (hfix : ∀ i, ¬ piv i → old i = new i) :
    tag.map old = tag.map new := by
  induction tag with
  | nil => rfl
  | cons i tag ih =>
    have hi : ¬ piv i := hdis i (by simp)
    have ht : ∀ j ∈ tag, ¬ piv j := by intro j hj; exact hdis j (by simp [hj])
    simp [hfix i hi, ih ht]

theorem tagged_observation_agrees {A B C : Type} (old new : Nat → A)
    (piv : Nat → Prop) (tag : List Nat) (addr : B) (read : List A → B → C)
    (hdis : ∀ i ∈ tag, ¬ piv i)
    (hfix : ∀ i, ¬ piv i → old i = new i) :
    read (tag.map old) addr = read (tag.map new) addr := by
  rw [dependency_inputs_agree old new piv tag hdis hfix]

-- Conditional affine-address factorization: equality of the small
-- profile implies equality of the potentially enormous absolute index.
theorem profile_index_agrees {A B C : Type} (profile : A → B)
    (index : B → C) (x y : A) (h : profile x = profile y) :
    index (profile x) = index (profile y) := by rw [h]

theorem active_projection_separates {A : Type} (x y : Nat → A)
    (S : List Nat) (i : Nat) (hi : i ∈ S) (hne : x i ≠ y i) :
    S.map x ≠ S.map y := by
  intro h
  have hc : ∀ (T : List Nat), (T.map x = T.map y) → ∀ j ∈ T, x j = y j := by
    intro T
    induction T with
    | nil => simp
    | cons a T ih =>
      intro ht j hj
      simp only [List.map_cons, List.cons.injEq] at ht
      simp at hj
      cases hj with
      | inl he => subst j; exact ht.1
      | inr hm => exact ih ht.2 j hm
  exact hne (hc S h i hi)

#print axioms access_agrees
#print axioms transcript_agrees
#print axioms dependency_inputs_agree
#print axioms tagged_observation_agrees
#print axioms profile_index_agrees
#print axioms active_projection_separates
end L2126
