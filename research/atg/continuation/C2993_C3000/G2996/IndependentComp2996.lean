import Std
namespace ATG.IndependentComp2996

-- Exact logical alternative at an accepted proof-bearing compensation.
-- Given a genuine target witness, either the visible menu succeeds or
-- its actual projection contains a missing block-union divisor.
theorem compensation_alternative {W A : Type}
    (Val : W → Prop) (divisor visible : A → Prop)
    (pi : W → List A) (lift : List A → W)
    (law : ∀ w, Val w →
      (∀ a ∈ pi w, divisor a) ∧
      ((∀ a ∈ pi w, visible a) → Val (lift (pi w))))
    (w : W) (hw : Val w) :
    (∃ xs : List A, (∀ a ∈ xs, visible a) ∧ Val (lift xs)) ∨
    (∀ a ∈ pi w, divisor a) ∧ ¬ (∀ a ∈ pi w, visible a) := by
  obtain ⟨hd,hv⟩ := law w hw
  classical
  by_cases h : ∀ a ∈ pi w, visible a
  · exact .inl ⟨pi w,h,hv h⟩
  · exact .inr ⟨hd,h⟩

theorem no_lift_forces_factor {W A G : Type}
    (Val : W → Prop) (divisor : A → Prop) (visible : A → Bool)
    (pi : W → List A) (lift : List A → W)
    (law : ∀ w, Val w → (∀ a ∈ pi w, divisor a) ∧
      ((∀ a ∈ pi w, visible a = true) → Val (lift (pi w))))
    (no : ¬ ∃ xs : List A, (∀ a ∈ xs, visible a = true) ∧ Val (lift xs))
    (gcd : A → G) (factor : G → Prop)
    (split : ∀ a, divisor a → visible a = false → factor (gcd a))
    (w : W) (hw : Val w) : ∃ a ∈ pi w, factor (gcd a) := by
  obtain ⟨hd,hv⟩ := law w hw
  classical
  by_cases h : ∃ a ∈ pi w, factor (gcd a)
  · exact h
  · exfalso
    have ha : ∀ a ∈ pi w, visible a = true := by
      intro a hm
      cases hv' : visible a with
      | true => rfl
      | false => exact False.elim (h ⟨a,hm,split a (hd a hm) hv'⟩)
    exact no ⟨pi w,ha,hv ha⟩

-- Event-level union accounting. Under the same independent product
-- experiment the two attack-success sets cover all accepted certificates.
theorem accepted_in_union {X : Type} (accept attackY attackH : X → Prop)
    (h : ∀ x, accept x → attackY x ∨ attackH x)
    (x : X) (hx : accept x) : attackY x ∨ attackH x := h x hx

theorem count_bound (accepted sy sh : Nat) (h : accepted ≤ sy + sh) :
    accepted - sy ≤ sh := by omega

#print axioms compensation_alternative
#print axioms no_lift_forces_factor
#print axioms accepted_in_union
#print axioms count_bound
end ATG.IndependentComp2996
