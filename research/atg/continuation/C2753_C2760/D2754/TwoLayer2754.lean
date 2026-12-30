import Std
namespace D2754

/-- Exact semantics of the fixed raw inner formula builder.
    No completeness of the supplied alleged solver is assumed. -/
structure NativeQuery (Seed Target F W : Type) where
  eval : Seed → Target
  raw : Target → F
  Val : F → W → Prop
  exists_val : ∀ y, (∃ w, Val (raw y) w) ↔ ∃ s, eval s=y

def innerAccept {Seed Target F W : Type} (Q:NativeQuery Seed Target F W)
    (g:F→W) (y:Target) : Prop := Q.Val (Q.raw y) (g (Q.raw y))

def missed {F W : Type} (Val:F→W→Prop) (g:F→W) (f:F):Prop :=
    (∃ w,Val f w) ∧ ¬ Val f (g f)

-- The outer literal tester is the circuit for "the alleged inner
-- solver did not obtain a verified witness". Its satisfying
-- assignments contain the proposed target.
structure OuterQuery {Seed Target F W:Type} (Q:NativeQuery Seed Target F W)
    (g:F→W) where
  raw : F
  output:W→Target
  sound_output:∀ w,Q.Val raw w→¬innerAccept Q g (output w)
  complete_output:∀ y, ¬innerAccept Q g y →
    ∃ w,Q.Val raw w ∧ output w=y

theorem omitted_inner_negative {Seed Target F W : Type}
    (Q:NativeQuery Seed Target F W) (g:F→W) (y:Target)
    (h:∀ s,Q.eval s≠y) : ¬innerAccept Q g y := by
  intro hv
  obtain ⟨s,hs⟩ := (Q.exists_val y).mp ⟨g (Q.raw y),hv⟩
  exact h s hs

theorem outer_tester_sat {Seed Target F W : Type}
    (Q:NativeQuery Seed Target F W) (g:F→W)
    (O:OuterQuery Q g) (y:Target) (h:∀ s,Q.eval s≠y) :
    ∃ w,Q.Val O.raw w := by
  obtain ⟨w,hw,_⟩ := O.complete_output y (omitted_inner_negative Q g y h)
  exact ⟨w,hw⟩

/-- A returned false non-output necessarily gives an actual satisfiable
    inner query on which the same alleged solver misses. -/
theorem false_avoid_inner_failure {Seed Target F W : Type}
    (Q:NativeQuery Seed Target F W) (g:F→W) (O:OuterQuery Q g)
    (hw:Q.Val O.raw (g O.raw))
    (s:Seed) (hs:Q.eval s=O.output (g O.raw)) :
    missed Q.Val g (Q.raw (O.output (g O.raw))) := by
  refine ⟨(Q.exists_val _).mpr ⟨s,hs⟩,?_⟩
  exact O.sound_output _ hw

/-- Complete three-way source distinction for actual paid Avoid:
    outside target, missed inner SAT witness, or missed outer SAT witness. -/
theorem avoid_localizes {Seed Target F W : Type}
    (Q:NativeQuery Seed Target F W) (g:F→W)
    (O:OuterQuery Q g) (y:Target) (hy:∀ s,Q.eval s≠y) :
    (Q.Val O.raw (g O.raw) ∧ ∀ s,Q.eval s≠O.output (g O.raw)) ∨
    missed Q.Val g (Q.raw (O.output (g O.raw))) ∨
    missed Q.Val g O.raw := by
  classical
  by_cases hw:Q.Val O.raw (g O.raw)
  · by_cases hh:∃ s,Q.eval s=O.output (g O.raw)
    · obtain ⟨s,hs⟩ := hh
      exact Or.inr (Or.inl (false_avoid_inner_failure Q g O hw s hs))
    · exact Or.inl ⟨hw,fun s he=>hh ⟨s,he⟩⟩
  · exact Or.inr (Or.inr ⟨outer_tester_sat Q g O y hy,hw⟩)

/-- Local completeness on these two concrete query shapes suffices;
    no completeness for all SAT formulas needed for this implication. -/
theorem local_complete_avoid {Seed Target F W : Type}
    (Q:NativeQuery Seed Target F W) (g:F→W)
    (O:OuterQuery Q g) (y:Target) (hy:∀ s,Q.eval s≠y)
    (hin:∀ t,(∃ w,Q.Val (Q.raw t) w)→innerAccept Q g t)
    (hout:(∃ w,Q.Val O.raw w)→Q.Val O.raw (g O.raw)) :
    Q.Val O.raw (g O.raw) ∧ ∀ s,Q.eval s≠O.output (g O.raw) := by
  have hw := hout (outer_tester_sat Q g O y hy)
  refine ⟨hw,?_⟩
  intro s hs
  have hf := false_avoid_inner_failure Q g O hw s hs
  exact hf.2 (hin _ hf.1)

#print axioms omitted_inner_negative
#print axioms outer_tester_sat
#print axioms false_avoid_inner_failure
#print axioms avoid_localizes
#print axioms local_complete_avoid
end D2754
