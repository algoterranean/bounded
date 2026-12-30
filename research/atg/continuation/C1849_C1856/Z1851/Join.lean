import Std
namespace Z1851

/-- Full local support witnesses survive every prefix projection. -/
theorem prefix_survives {A F : Type} (row : F → A → Bool)
    (v : A → Bool) (P : F → Bool) (p : A → Bool)
    (h : ∀ i a, P i=true → row i a = v a)
    (i : F) (hi : P i=true) (a : A) (_ha : p a=true) :
    row i a = v a := h i a hi

/-- Compatible assignments can be joined on an overlapping scope. -/
theorem glue_two {V : Type} (s t : V → Bool) (u v : V → Bool)
    (compat : ∀ x, s x=true → t x=true → u x=v x) :
    ∃ w : V → Bool, (∀ x, s x=true → w x=u x) ∧
                    (∀ x, t x=true → w x=v x) := by
  refine ⟨fun x => if s x then u x else v x, ?_, ?_⟩
  · intro x hx; simp [hx]
  · intro x hx
    cases hs : s x
    · simp [hs]
    · simpa [hs] using compat x hs hx

/-- Shared coordinate equality transports along a running-intersection path. -/
theorem path_glue {V : Type} (u v w : V → Bool) (x : V)
    (h₁ : u x=v x) (h₂ : v x=w x) : u x=w x := h₁.trans h₂

/-- Any true projected mask must hit a verified negative cut. -/
theorem signed_intersect {A : Type} (C : (A → Bool) → Bool)
    (mono : ∀ u v, (∀ x, u x=true → v x=true) → C u=true → C v=true)
    (mask D : A → Bool) (hm : C mask=true)
    (hd : C (fun x => !D x)=false) :
    ∃ x, mask x=true ∧ D x=true := by
  classical
  by_cases h : ∃ x, mask x=true ∧ D x=true
  · exact h
  · have hv : ∀ x, mask x=true → (!D x)=true := by
      intro x hx
      cases hD : D x
      · simp
      · exact False.elim (h ⟨x,hx,hD⟩)
    have he := mono mask (fun x => !D x) hv hm
    rw [hd] at he
    contradiction

/-- A fixed catalogue of L indexed leaves gives finite spent fuel. -/
theorem promotion_consumes (L p : Nat) (hp : p<L) :
    L-(p+1) < L-p := by omega

#print axioms prefix_survives
#print axioms glue_two
#print axioms path_glue
#print axioms signed_intersect
#print axioms promotion_consumes
end Z1851
