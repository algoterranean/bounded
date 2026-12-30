import Std

theorem padded_coverage_sound {F G A : Type} (Unsat : F → Prop)
    (Pad : F → G) (Neg : G → Prop) (Accept : A → G → Prop)
    (soundV : ∀ a g, Accept a g → Neg g)
    (preserve : ∀ f, Neg (Pad f) → Unsat f)
    (f : F) (a : A) (h : Accept a (Pad f)) : Unsat f :=
  preserve f (soundV a (Pad f) h)

theorem portfolio_sound {F A : Type} (Neg : F → Prop)
    (Accept : A → F → Prop) (soundV : ∀ a f, Accept a f → Neg f)
    (f : F) (h : ∃ a, Accept a f) : Neg f := by
  obtain ⟨a,ha⟩ := h
  exact soundV a f ha

theorem inaccessible_variant {F Z A : Type} (Accept : A → F → Z → Prop)
    (f : F) (a : A) (h : ¬ ∃ z, Accept a f z) :
    ∀ z, ¬ Accept a f z :=
  fun z hz => h ⟨z,hz⟩

theorem padded_mass_domination (hit cover total : Nat)
    (h1 : hit ≤ cover) (h2 : cover ≤ total) : hit ≤ total :=
  Nat.le_trans h1 h2

#print axioms padded_coverage_sound
#print axioms portfolio_sound
#print axioms inaccessible_variant
#print axioms padded_mass_domination
