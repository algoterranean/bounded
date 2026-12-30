import Std

namespace PathFactor2691
/-- After a fixed observable view path, full receipt variables of each
slot are independent. Actual source-factorization is verified separately. -/
theorem independent_receipts {m : Nat} {W : Type} (R : Fin m→W→Prop) :
    (∃ ws : Fin m→W,∀ i,R i (ws i)) ↔ ∀ i,∃ w,R i w := by
  constructor
  · rintro ⟨ws,h⟩ i
    exact ⟨ws i,h i⟩
  · intro h
    exact ⟨fun i=>Classical.choose (h i),fun i=>Classical.choose_spec (h i)⟩

theorem infeasible_path_has_empty_row {m : Nat} {W : Type}
    (R : Fin m→W→Prop) (h : ¬∃ ws : Fin m→W,∀ i,R i (ws i)) :
    ∃ i,¬∃ w,R i w := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  apply (independent_receipts R).mpr
  intro i
  apply Classical.byContradiction
  intro hi
  exact hn ⟨i,hi⟩

/-- The OR-of-paths guard formula is false exactly when no path has
all its independent receipts. This is semantic, not a compiled CNF. -/
theorem path_family_infeasible {I W : Type} {m : Nat} (R : I→Fin m→W→Prop) :
    (¬∃ p : I,∃ ws : Fin m→W,∀ i,R p i (ws i)) ↔
    ∀ p,∃ i,¬∃ w,R p i w := by
  constructor
  · intro h p
    exact infeasible_path_has_empty_row (R p) (fun h'=>h ⟨p,h'⟩)
  · rintro h ⟨p,ws,hw⟩
    obtain ⟨i,hi⟩ := h p
    exact hi ⟨ws i,hw i⟩

/-- Local gate implication: one blocked row in each possible path
forces all selector flags false; any active selector is impossible. -/
theorem selector_contradiction {I : Type} (active : I→Prop)
    (some : ∃ p,active p) (block : ∀ p,¬active p) : False := by
  obtain ⟨p,hp⟩ := some
  exact block p hp

/-- Conditional hard path existence from global short-proof obstruction
and a polynomial composition guarantee supplied as an external theorem. -/
theorem hard_path {I J : Type} (Empty Small : I→J→Prop)
    (globalHard : ¬∀ p:I,∃ i:J, Empty p i∧Small p i) :
    ∃ p:I,∀ i:J,Empty p i→¬Small p i := by
  classical
  apply Classical.byContradiction
  intro h
  apply globalHard
  intro p
  apply Classical.byContradiction
  intro hp
  apply h
  refine ⟨p,?_⟩
  intro i hi hs
  exact hp ⟨i,hi,hs⟩

#print axioms independent_receipts
#print axioms infeasible_path_has_empty_row
#print axioms path_family_infeasible
#print axioms selector_contradiction
#print axioms hard_path
end PathFactor2691
