import Std
namespace Z1987

/-- A checked derived constraint may intersect the current cell without
    losing any actual solution. -/
theorem consequence_shrink {A : Type} (Cell Val Eqn : A → Prop)
    (sound : ∀ a, Cell a → Val a → Eqn a) (a : A) :
    (Cell a ∧ Val a) ↔ (Cell a ∧ Eqn a ∧ Val a) := by
  constructor
  · rintro ⟨hc,hv⟩
    exact ⟨hc,sound a hc hv,hv⟩
  · rintro ⟨hc,_,hv⟩
    exact ⟨hc,hv⟩

theorem split_cover {A : Type} (Cell : A → Prop) (b : A → Bool)
    (a : A) : Cell a ↔ (Cell a ∧ b a = false) ∨ (Cell a ∧ b a = true) := by
  constructor
  · intro h
    cases hb : b a with
    | false => exact Or.inl ⟨h,rfl⟩
    | true => exact Or.inr ⟨h,rfl⟩
  · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h

theorem split_disjoint {A : Type} (b : A → Bool) (a : A) :
    ¬ (b a = false ∧ b a = true) := by
  rintro ⟨h₀,h₁⟩
  rw [h₀] at h₁
  contradiction

theorem actual_resolution (p q b : Bool)
    (h₁ : p || b = true) (h₂ : q || !b = true) :
    p || q = true := by
  cases p <;> cases q <;> cases b <;> simp_all

theorem projection_disjoint {A B : Type} (V C D : A → Prop) (p : A → B)
    (det : ∀ a b, V a → V b → p a = p b → a=b)
    (disj : ∀ a, ¬ (C a ∧ D a)) :
    ¬ ∃ a b, V a ∧ V b ∧ C a ∧ D b ∧ p a = p b := by
  rintro ⟨a,b,ha,hb,hc,hd,h⟩
  have he := det a b ha hb h
  subst b
  exact disj a ⟨hc,hd⟩

theorem safe_negative {F W X : Type} (Val : F → W → Prop)
    (decode : X → W) (f : F)
    (surj : ∀ w, Val f w → ∃ x, decode x=w)
    (noRoot : ∀ x, ¬ Val f (decode x)) :
    ∀ w, ¬ Val f w := by
  intro w hw
  obtain ⟨x,hx⟩ := surj w hw
  exact noRoot x (hx ▸ hw)

theorem winning_escape {X : Type} (Pass Covered : X → Prop)
    (sound : ∀ x, Covered x → Pass x)
    (failure : ∃ x, ¬ Pass x) : ∃ x, ¬ Covered x := by
  obtain ⟨x,h⟩ := failure
  exact ⟨x,fun hc => h (sound x hc)⟩

#print axioms consequence_shrink
#print axioms split_cover
#print axioms split_disjoint
#print axioms actual_resolution
#print axioms projection_disjoint
#print axioms safe_negative
#print axioms winning_escape
end Z1987
