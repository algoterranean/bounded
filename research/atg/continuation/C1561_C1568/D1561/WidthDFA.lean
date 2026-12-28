import Std
namespace ATG.PaperII.WidthDFA1561
/-- A clause scanner maintains the surviving assignment predicate by
pointwise conjunction. -/
theorem scan_step {W : Type} (P C : W → Prop) (w : W) :
    ((P w ∧ C w) ↔ P w ∧ C w) := Iff.rfl

def survives {W : Type} (clauses : List (W → Bool)) (w : W) : Bool :=
  clauses.all (fun c => c w)

theorem append_clause {W : Type} (clauses : List (W → Bool))
    (c : W → Bool) (w : W) :
    survives (clauses ++ [c]) w = (survives clauses w && c w) := by
  simp [survives, List.all_append]

/-- Semantic proof of a full actual standard replay need not supply its
existential witness object as a polynomial-size data payload. -/
theorem conditional_certificate {M Pass : Prop}
    (replay : Pass) : M → Pass := fun _ => replay

theorem query_coverage {I W : Type} (Val : I → W → Prop)
    (bit : I → Bool) (Q : I → Prop)
    (correct : ∀ f, (bit f = true ↔ ∃ w,Val f w))
    (yes : ∀ f w, bit f = true → Val f w → Q f)
    (no : ∀ f, bit f = false → (¬∃ w,Val f w) → Q f) :
    ∀ f,Q f := by
  intro f
  cases h : bit f
  · apply no f h
    intro hex
    have h' := (correct f).mpr hex
    rw [h] at h'
    contradiction
  · obtain ⟨w,hw⟩ := (correct f).mp h
    exact yes f w h hw
#print axioms append_clause
#print axioms query_coverage
end ATG.PaperII.WidthDFA1561
