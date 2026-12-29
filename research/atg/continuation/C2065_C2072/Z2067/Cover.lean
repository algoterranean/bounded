import Std
namespace Z2067
/-- Stopping with a projected affine envelope may overapproximate the
    actual nonlinear source, but includes each genuine source output. -/
theorem stop_image_cover {A L : Type} (TruePath Cell : A → Prop)
    (p : A → L) (incl : ∀ a, TruePath a → Cell a)
    (a : A) (h : TruePath a) : ∃ x, Cell x ∧ p x=p a :=
  ⟨a,incl a h,rfl⟩

theorem proof_consequence {A : Type} (Val Goal : A → Prop)
    (receipt : ∀ a, Val a → Goal a) (a : A) :
    Val a ↔ Val a ∧ Goal a := by
  constructor
  · intro h; exact ⟨h,receipt a h⟩
  · exact And.left

theorem split_preserves {A : Type} (Cell : A → Prop) (b : A → Bool)
    (a : A) (h : Cell a) : (Cell a ∧ b a=false) ∨ (Cell a ∧ b a=true) := by
  cases hb : b a with
  | false => exact Or.inl ⟨h,rfl⟩
  | true => exact Or.inr ⟨h,rfl⟩

theorem descriptor_total {K L : Type} (chart : K → Option L) (k : K) :
    (∃ l, chart k=some l) ∨ chart k=none := by
  cases h : chart k with
  | none => exact Or.inr rfl
  | some l => exact Or.inl ⟨l,rfl⟩

theorem literal_or_semantic_truth (F G : Prop) (sign : Bool)
    (eqv : F ↔ G) (checked : (sign=true) ↔ G) : (sign=true) ↔ F :=
  checked.trans eqv.symm

theorem all_descriptors_cover {A L : Type} (Val : A → Prop)
    (Cells : A → Prop) (Desc : A → L) (Palette : L → Prop)
    (inside : ∀ a, Val a → Cells a)
    (image : ∀ a, Cells a → Palette (Desc a)) :
    ∀ a, Val a → Palette (Desc a) := fun a h => image a (inside a h)

theorem positive_event {S : Type} (Good Pass : S → Prop)
    (cover : ∀ s, Good s → Pass s) (someGood : ∃ s, Good s) :
    ∃ s, Pass s := by
  obtain ⟨s,h⟩ := someGood
  exact ⟨s,cover s h⟩

#print axioms stop_image_cover
#print axioms proof_consequence
#print axioms split_preserves
#print axioms descriptor_total
#print axioms literal_or_semantic_truth
#print axioms all_descriptors_cover
#print axioms positive_event
end Z2067
