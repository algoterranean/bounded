import Std
namespace Z2515

/-- The branch reservoir construction cannot be replaced by mere existence of an
ambient new small index. This is its exact logical interface. -/
theorem oldBranch {I : Type} (compatible : Prop) (branch : I → Prop)
    (incompat : (∀ i, ¬ branch i) → ¬ compatible) (h : compatible) :
    ∃ i, branch i := by
  classical
  by_cases hex : ∃ i, branch i
  · exact hex
  · exact False.elim (incompat (fun i hi => hex ⟨i, hi⟩) h)

/-- A scheduled witness attempt either introduces a witness with the final
structure's semantics or forbids such a witness in every ambient model.
Positive reflection follows. -/
theorem existentialReflection {Q : Type} (inner outer : Q → Prop)
    (decided : ∀ q, inner q ∨ ¬ outer q)
    (upward : ∀ q, inner q → outer q) :
    ∀ q, inner q ↔ outer q := by
  intro q
  constructor
  · exact upward q
  · intro h
    rcases decided q with hh | hh
    · exact hh
    · exact False.elim (hh h)

/-- Incompatibility certificates specialize under a realized finite
condition: this is the logical content, not a machine-level EF proof compiler. -/
theorem specializedNegation {Y Z : Type} (C : Y → Prop) (A : Y → Z → Prop)
    (hn : ∀ y z, ¬ (C y ∧ A y z)) (y : Y) (hy : C y) :
    ∀ z, ¬ A y z := by
  intro z hz
  exact hn y z ⟨hy,hz⟩

/-- Boundary reflection, which genuinely uses both a positive and negative
status and the availability of the boundary index in the smaller domain. -/
theorem boundaryOfSameDomain {I : Type} (A B : I → Prop) (succ : I → I)
    (reflect : ∀ i, A i ↔ B i)
    (bound : ∃ i, B i ∧ ¬ B (succ i)) :
    ∃ i, A i ∧ ¬ A (succ i) := by
  obtain ⟨i,h1,h2⟩ := bound
  exact ⟨i,(reflect i).mpr h1,fun h => h2 ((reflect (succ i)).mp h)⟩

/-- Reflection over a proper index subset does not imply boundary reflection.
The smaller chain skips the genuine transition. -/
theorem skippedBoundary :
    ∃ (inner : Nat → Prop) (outer : Nat → Prop),
      (∀ i, inner i ↔ outer (2*i)) ∧
      (∃ i, outer i ∧ ¬ outer (i+1)) ∧
      ¬ (∃ i, inner i ∧ ¬ outer (2*i+1)) := by
  refine ⟨fun i => i=0, fun i => i≤1, ?_, ?_, ?_⟩
  · intro i
    omega
  · exact ⟨1, by decide, by decide⟩
  · intro h
    obtain ⟨i, hi, hn⟩ := h
    change i=0 at hi
    subst i
    exact hn (by decide)

#print axioms oldBranch
#print axioms existentialReflection
#print axioms specializedNegation
#print axioms boundaryOfSameDomain
#print axioms skippedBoundary
end Z2515
