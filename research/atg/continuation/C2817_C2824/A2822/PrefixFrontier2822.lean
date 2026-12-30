import PaperII
namespace ATG.PaperII.PrefixFrontier2822

/-- Exact boundary exclusion. A short proof of P ∨ S can be specialized
on a suffix-only falsifier at every boundary on which S is falsifiable. -/
theorem boundary_specialize {B X Y : Type} (P : B → X → Prop)
    (S : B → Y → Prop) (win : ∀ b x y, P b x ∨ S b y)
    (b : B) (y : Y) (bad : ¬ S b y) : ∀ x, P b x := by
  intro x
  exact (win b x y).resolve_right bad

/-- Only boundary sections on which the suffix has no falsifier require
an independent prefix justification. This is a finite-section criterion,
not a generic proof truncation theorem. -/
theorem boundary_complete {B X Y : Type} (P : B → X → Prop)
    (S : B → Y → Prop) (win : ∀ b x y, P b x ∨ S b y)
    (extra : ∀ b, (∀ y, S b y) → ∀ x, P b x) : ∀ b x, P b x := by
  intro b x
  by_cases h : ∀ y, S b y
  · exact extra b h x
  · apply Classical.byContradiction
    intro hn
    exact h (fun y => (win b x y).resolve_left hn)

/-- A failure through j immediately specializes the next candidate:
no falsifier is needed for the whole remaining suffix when that suffix
is a single final stage. -/
theorem final_candidate {Z : Type}
    (q : Nat → (Nat → Z) → Prop) (r : Nat)
    (causal : ∀ i h h', (∀ j ≤ i, h j = h' j) → (q i h ↔ q i h'))
    (win : ∀ h, ∃ i < r+1, q i h)
    (prior : ∃ h, ∀ i < r, ¬ q i h) :
    ∃ h : Nat → Z, ∀ z : Z, q r (fun i => if i = r then z else h i) := by
  obtain ⟨h, hf⟩ := prior
  refine ⟨h, ?_⟩
  intro z
  let h' : Nat → Z := fun i => if i = r then z else h i
  obtain ⟨i, hi, hw⟩ := win h'
  have heq : i = r := by
    apply Classical.byContradiction
    intro hn
    have hil : i < r := by omega
    have hs : ∀ j ≤ i, h' j = h j := by
      intro j hj
      have hjr : j ≠ r := by omega
      simp [h', hjr]
    exact hf i hil ((causal i h' h hs).mp hw)
  subst i
  exact hw

/-- The essential-length window can be used to prove a literal raw formula
at any smaller input length, provided the source at that scale certifies
a fixed candidate and its output is actually rejected. -/
theorem raw_window_negative (N : Nat → Nat) (g : Nat → Word → Word)
    (good : Nat → Prop)
    (wcover : ∀ m, ∃ n, good n ∧ m ≤ N n)
    (correct : ∀ n, good n → ∀ F a, F.length ≤ N n →
      RawParser.verify F a = true →
      RawParser.verify F (g n F) = true)
    (F : Word) (unsat : ∀ a, RawParser.verify F a = false) :
    ∃ n, good n ∧ F.length ≤ N n ∧
      RawParser.verify F (g n F) = false ∧
      ∀ a, RawParser.verify F a = false := by
  obtain ⟨n, hg, hn⟩ := wcover F.length
  refine ⟨n, hg, hn, unsat _, ?_⟩
  intro a
  cases h : RawParser.verify F a
  · rfl
  · have hv := correct n hg F a hn h
    rw [unsat _] at hv
    contradiction

#print axioms boundary_specialize
#print axioms boundary_complete
#print axioms final_candidate
#print axioms raw_window_negative
end ATG.PaperII.PrefixFrontier2822
