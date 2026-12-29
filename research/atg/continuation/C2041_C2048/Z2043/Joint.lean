import Std
namespace Z2043

/-- Adding chronological guards and possibly new phase variables cannot
    create new compatible canonical orbit labels. -/
theorem quotient_monotone {C T U : Type} (Old : C → T → Prop)
    (New : C → U → Prop) (forget : U → T)
    (retain : ∀ c u, New c u → Old c (forget u))
    (c : C) (hn : ∃ u, New c u) : ∃ t, Old c t := by
  obtain ⟨u,hu⟩ := hn
  exact ⟨forget u,retain c u hu⟩

theorem coherent_section {C T W : Type} (Compatible : C → T → Prop)
    (phase : C → T → Nat → W) (Val : Nat → W → Prop)
    (checked : ∀ c t, Compatible c t → ∀ i, Val i (phase c t i))
    (c : C) (t : T) (h : Compatible c t) : ∀ i, Val i (phase c t i) :=
  checked c t h

theorem repeated_phase {A T W : Type} (classOf : A → Nat)
    (phase : T → Nat → W) (t : T) (i j : A)
    (h : classOf i=classOf j) : phase t (classOf i)=phase t (classOf j) := by
  rw [h]

theorem independent_not_joint :
    (∃ b : Bool, b=false) ∧ (∃ b : Bool, b=true) ∧
    ¬ (∃ b : Bool, b=false ∧ b=true) := by
  refine ⟨⟨false,rfl⟩,⟨true,rfl⟩,?_⟩
  rintro ⟨b,h₀,h₁⟩
  rw [h₀] at h₁
  contradiction

theorem envelope_label_cover {A L : Type} (Actual Envelope : A → Prop)
    (incl : ∀ a, Actual a → Envelope a) (p : A → L)
    (a : A) (ha : Actual a) : ∃ b, Envelope b ∧ p b=p a :=
  ⟨a,incl a ha,rfl⟩

theorem hard_image_retrieval {C L W : Type} (Q E : C → Prop)
    (incl : ∀ c, Q c → E c) (p : C → L) (decode : L → W)
    (Hard : W → Prop) (sound : ∀ c, Q c → Hard (decode (p c)))
    (h : ∃ c, Q c) : ∃ l, (∃ c, E c ∧ p c=l) ∧ Hard (decode l) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨p c,⟨c,incl c hc,rfl⟩,sound c hc⟩

theorem actual_lift {A B : Type} (Q : A → Prop) (Val : B → Prop)
    (f : A → B) (sound : ∀ a, Q a → Val (f a))
    (a : A) (h : Q a) : ∃ b, Val b := ⟨f a,sound a h⟩

#print axioms quotient_monotone
#print axioms coherent_section
#print axioms repeated_phase
#print axioms independent_not_joint
#print axioms envelope_label_cover
#print axioms hard_image_retrieval
#print axioms actual_lift
end Z2043
