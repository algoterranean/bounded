import Std

theorem resolve_sound {L : Type} (trueLit : L → Prop) (l r : L)
    (A B : L → Prop)
    (opposite : ¬(trueLit l ∧ trueLit r))
    (left : trueLit l ∨ ∃ x, A x ∧ trueLit x)
    (right : trueLit r ∨ ∃ x, B x ∧ trueLit x) :
    ∃ x, (A x ∨ B x) ∧ trueLit x := by
  cases left with
  | inl hl =>
    cases right with
    | inl hr => exact False.elim (opposite ⟨hl,hr⟩)
    | inr hb =>
      obtain ⟨x,hx,ht⟩ := hb
      exact ⟨x,Or.inr hx,ht⟩
  | inr ha =>
    obtain ⟨x,hx,ht⟩ := ha
    exact ⟨x,Or.inl hx,ht⟩

theorem cover_pair {V : Type} (covered inClause : V → Prop)
    (h : ∀ x y, inClause x → inClause y → x ≠ y → covered x ∨ covered y) :
    ∀ x y, inClause x → inClause y → ¬covered x → ¬covered y → x=y := by
  intro x y hx hy h1 h2
  classical
  by_cases heq : x = y
  · exact heq
  · exfalso
    exact (h x y hx hy heq).elim h1 h2

theorem maximal_matching_cover {V : Type} (edges : V → V → Prop)
    (endpoint : V → Prop)
    (cannotAdd : ∀ x y, edges x y → ¬(¬endpoint x ∧ ¬endpoint y)) :
    ∀ x y, edges x y → endpoint x ∨ endpoint y := by
  intro x y h
  classical
  by_cases hx : endpoint x
  · exact Or.inl hx
  · by_cases hy : endpoint y
    · exact Or.inr hy
    · exact False.elim (cannotAdd x y h ⟨hx,hy⟩)

#print axioms resolve_sound
#print axioms cover_pair
#print axioms maximal_matching_cover
