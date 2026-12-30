import Std
namespace Z2523

def mid (l r : Nat) : Nat := l + (r-l)/2

theorem midpoint_inside {l r : Nat} (h : l+1 < r) :
    l < mid l r ∧ mid l r < r := by
  unfold mid
  omega

theorem midpoint_left_shrink {l r : Nat} (h : l+1 < r) :
    2*(mid l r-l) ≤ r-l := by
  unfold mid
  omega

theorem midpoint_right_shrink {l r : Nat} (h : l+1 < r) :
    2*(r-mid l r) ≤ (r-l)+1 := by
  unfold mid
  omega

/-- Both possible signed receipts preserve the lower-true upper-false invariant. -/
theorem signedStep {A : Nat → Prop} {l r : Nat}
    (ha : A l) (hb : ¬ A r) (h : l+1 < r)
    (receipt : A (mid l r) ∨ ¬ A (mid l r)) :
    (A l ∧ ¬ A (mid l r) ∧ l < mid l r) ∨
    (A (mid l r) ∧ ¬ A r ∧ mid l r < r) := by
  rcases midpoint_inside h with ⟨h1,h2⟩
  rcases receipt with hp | hn
  · exact Or.inr ⟨hp,hb,h2⟩
  · exact Or.inl ⟨ha,hn,h1⟩

/-- A verified path ending with paid width one gives a genuine adjacent failure. -/
theorem terminalBoundary {A : Nat → Prop} {l r : Nat}
    (hp : A l) (hn : ¬ A r) (h : r=l+1) :
    A l ∧ ¬ A (l+1) := by
  subst r
  exact ⟨hp,hn⟩

/-- Uniform certificates on a monotone chain can be reconstructed from one
adjacent boundary: this is only the propositional interface to actual feasible
prefix witness / EF proof transport. -/
theorem signedFromBoundary {Pos Neg : Nat → Prop} {l : Nat}
    (hp : Pos l) (hn : Neg (l+1))
    (left : ∀ i j, i ≤ j → Pos j → Pos i)
    (right : ∀ i j, i ≤ j → Neg i → Neg j) :
    ∀ i, Pos i ∨ Neg i := by
  intro i
  by_cases h : i≤l
  · exact Or.inl (left i l h hp)
  · exact Or.inr (right (l+1) i (by omega) hn)

/-- Standard finite binary search. This is NOT a theorem on a nonstandard
internal path, since induction is exactly what is unavailable in PV hulls. -/
theorem finiteBoundary (A : Nat → Prop) (l r : Nat) (hlt : l<r)
    (hp : A l) (hn : ¬ A r) :
    ∃ i, l≤i ∧ i<r ∧ A i ∧ ¬ A (i+1) := by
  classical
  let P := fun w => ∀ l r : Nat, r-l=w → l<r → A l → ¬ A r →
      ∃ i, l≤i ∧ i<r ∧ A i ∧ ¬ A (i+1)
  have ih : ∀ w, P w := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w rec =>
      intro l r hw hlr ha hb
      by_cases adj : r=l+1
      · exact ⟨l,Nat.le_refl l,hlr,ha,by simpa [adj] using hb⟩
      · have hlt2 : l+1<r := by omega
        obtain ⟨hl,hr⟩ := midpoint_inside hlt2
        by_cases hA : A (mid l r)
        · obtain ⟨i,hi1,hi2,hi3,hi4⟩ :=
            rec (r-mid l r) (by omega) (mid l r) r rfl hr hA hb
          exact ⟨i,by omega,hi2,hi3,hi4⟩
        · obtain ⟨i,hi1,hi2,hi3,hi4⟩ :=
            rec (mid l r-l) (by omega) l (mid l r) rfl hl ha hA
          exact ⟨i,hi1,by omega,hi3,hi4⟩
  exact ih (r-l) l r rfl hlt hp hn

/-- Exact abstract cap obstruction after reflected path failure. If a common
ambient cap implies a path, then failure forces a missing index at each cap. -/
theorem capObstruction {I C : Type} (covered : I → C → Prop)
    (path : Prop) (h : ¬ path) (collect : ∀ c, (∀ i, covered i c) → path) :
    ∀ c, ∃ i, ¬ covered i c := by
  classical
  intro c
  by_cases he : ∃ i, ¬ covered i c
  · exact he
  · exfalso
    apply h
    apply collect c
    intro i
    by_cases hi : covered i c
    · exact hi
    · exact False.elim (he ⟨i,hi⟩)

/-- This abstract saturation interface is restricted to a single bounded index.
It is NOT a proof of recursive saturation or its existence. -/
theorem saturatedMissing {I : Type} (covered : I → Nat → Prop)
    (h : ∀ n, ∃ i, ¬ covered i n)
    (mono : ∀ i a b, a≤b → covered i a → covered i b)
    (sat : (∀ n, ∃ i, ∀ j≤n, ¬ covered i j) → ∃ i, ∀ j, ¬ covered i j) :
    ∃ i, ∀ j, ¬ covered i j := by
  apply sat
  intro n
  obtain ⟨i,hi⟩ := h n
  exact ⟨i,fun j hj hc => hi (mono i j n hj hc)⟩

/-- An undecided bounded index must be outside the EF-complete inner domain. -/
theorem missingIsNew {I : Type} (old : I → Prop) (covered : I → Nat → Prop)
    (oldComplete : ∀ i, old i → ∃ c, covered i c)
    (i : I) (missing : ∀ c, ¬ covered i c) :
    ¬ old i := by
  intro h
  obtain ⟨c,hc⟩ := oldComplete i h
  exact missing c hc

#print axioms capObstruction
#print axioms saturatedMissing
#print axioms missingIsNew
#print axioms midpoint_inside
#print axioms midpoint_left_shrink
#print axioms midpoint_right_shrink
#print axioms signedStep
#print axioms terminalBoundary
#print axioms signedFromBoundary
#print axioms finiteBoundary
end Z2523
