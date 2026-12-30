import Std
namespace ATG.PHMenu2978
-- Exact raw-key union. The oracle decoder may output genuine or invalid
-- candidate assignments; only verification permits a positive mark.
def marked (V : F → W → Prop) (B : List (F × W)) (f : F) : Prop :=
  ∃ w, (f,w) ∈ B ∧ V f w

theorem yes_sound (V : F → W → Prop) (B : List (F × W)) (f : F) :
    marked V B f → ∃ w, V f w := by
  intro h
  obtain ⟨w,_,hw⟩ := h
  exact ⟨w,hw⟩

theorem no_safe (V : F → W → Prop) (B : List (F × W)) (f : F) (w : W)
    (h : (f,w) ∈ B) (hn : ¬ marked V B f) : ¬ V f w :=
  fun hv => hn ⟨w,h,hv⟩

theorem advertised_safe (V : F → W → Prop) (B : List (F × W))
    (decode : A → List (F × W))
    (cover : ∀ a pair, pair ∈ decode a → pair ∈ B)
    (a : A) (f : F) (w : W) (h : (f,w) ∈ decode a) :
    (∃ v, marked V B f ∧ V f v) ∨ (¬ marked V B f ∧ ¬V f w) := by
  by_cases hm : marked V B f
  · obtain ⟨v,hv⟩ := yes_sound V B f hm
    exact Or.inl ⟨v,hm,hv⟩
  · exact Or.inr ⟨hm,no_safe V B f w (cover a (f,w) h) hm⟩

-- Exhaustive exact evaluation of a Boolean two-block quantified oracle.
def anyAll (xs : List α) (ys : List β) (p : α → β → Bool) : Bool :=
  xs.any (fun x => ys.all (p x))

theorem anyAll_exact (xs : List α) (ys : List β) (p : α → β → Bool) :
    anyAll xs ys p = true ↔ ∃ x ∈ xs, ∀ y ∈ ys, p x y = true := by
  simp [anyAll, List.any_eq_true, List.all_eq_true]

theorem budget_subclock (d h q c overhead : Nat)
    (_hpos : 0<c) (hsmall : c*(h+q)+overhead<d) :
    2^(c*(h+q)+overhead)<2^d := by
  exact Nat.pow_lt_pow_right (by decide) hsmall

#print axioms yes_sound
#print axioms no_safe
#print axioms advertised_safe
#print axioms anyAll_exact
#print axioms budget_subclock
end ATG.PHMenu2978
