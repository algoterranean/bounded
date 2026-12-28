import Std
namespace ROOT1351

/-- Finite unary resource inputs can be exhaustively scanned
within a rectangular range; the true candidate is included. -/
theorem bounded_pair_menu {X : Type} (f : Nat → Nat → X)
    (n a b : Nat) (ha : a ≤ n) (hb : b ≤ n) :
    f a b ∈ (List.range (n+1)).flatMap
      (fun i => (List.range (n+1)).map (f i)) := by
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨b,List.mem_range.mpr (by omega),rfl⟩

/-- Safe closure in a model is downward when every smaller unary
candidate is included in a bounded search. A violation of safety
at any smaller scalar is detectable in the larger bounded menu. -/
theorem violation_upward (bad : Nat → Prop) (a b : Nat)
    (ha : a ≤ b) (hbad : bad a) :
    ∃ i ∈ List.range (b+1), bad i :=
  ⟨a,List.mem_range.mpr (by omega),hbad⟩

theorem finite_safe_family {X : Type} (Bad : X → Prop)
    (small large : X → Prop) (included : ∀ x, small x → large x)
    (safe : ∀ x, large x → ¬Bad x) :
    ∀ x, small x → ¬Bad x :=
  fun x h => safe x (included x h)

/-- If actual deterministic record and unary fuel are mutually
computable over the old structure, the two expanded closure
predicates coincide, hence preserve the same universal safety. -/
theorem same_closure_same_safety {X : Type} (Bad : X → Prop)
    (recordHull fuelHull : X → Prop)
    (same : ∀ x, recordHull x ↔ fuelHull x) :
    (∀ x, recordHull x → ¬Bad x) ↔
    (∀ x, fuelHull x → ¬Bad x) := by
  constructor
  · intro h x hx
    exact h x ((same x).mpr hx)
  · intro h x hx
    exact h x ((same x).mp hx)

#print axioms bounded_pair_menu
#print axioms violation_upward
#print axioms finite_safe_family
#print axioms same_closure_same_safety
end ROOT1351
