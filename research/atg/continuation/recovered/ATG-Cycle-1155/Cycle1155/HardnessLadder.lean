import Std
namespace C1155
inductive ScoreTree where
  | leaf (score : Nat)
  | branch (score : Nat) (left right : ScoreTree)

def ScoreTree.score : ScoreTree → Nat
  | .leaf s => s
  | .branch s _ _ => s

def ScoreTree.Contains (v : Nat) : ScoreTree → Prop
  | .leaf s => v = s
  | .branch s l r => v = s ∨ l.Contains v ∨ r.Contains v

def ScoreTree.Valid (t b : Nat) : ScoreTree → Prop
  | .leaf s => s ≤ t
  | .branch s l r => (l.Valid t b ∧ r.Valid t b) ∧
      (l.score ≤ t → r.score ≤ t → s ≤ b)

-- Follow a maximal-hardness branch until the first threshold crossing.
theorem threshold_cross (tree : ScoreTree) (t b : Nat)
    (h : tree.Valid t b) (above : t < tree.score) :
    ∃ v, tree.Contains v ∧ t < v ∧ v ≤ b := by
  induction tree with
  | leaf s =>
    simp [ScoreTree.Valid, ScoreTree.score] at *
    omega
  | branch s l r il ir =>
    simp only [ScoreTree.Valid] at h
    simp only [ScoreTree.score] at above
    by_cases hl : t < l.score
    · obtain ⟨v,hv,hvt,hvb⟩ := il h.1.1 hl
      exact ⟨v, Or.inr (Or.inl hv), hvt,hvb⟩
    · by_cases hr : t < r.score
      · obtain ⟨v,hv,hvt,hvb⟩ := ir h.1.2 hr
        exact ⟨v, Or.inr (Or.inr hv), hvt,hvb⟩
      · have hsb := h.2 (Nat.le_of_not_gt hl) (Nat.le_of_not_gt hr)
        exact ⟨s, Or.inl rfl, above,hsb⟩

-- Abstract proof-budget pullback.
theorem pullback_hardness {old fresh : Nat → Prop} {b q : Nat}
    (hard : ¬ old b) (compile : fresh q → old b) : ¬ fresh q := by
  intro h
  exact hard (compile h)

theorem disjoint_join_hardness {left right joint : Nat → Prop} {b q : Nat}
    (hl : ¬ left b) (hr : ¬ right b)
    (fdp : joint q → left b ∨ right b) : ¬ joint q := by
  intro h
  rcases fdp h with h1 | h2
  · exact hl h1
  · exact hr h2

-- All challenged instances share a fresh witness block; candidate failures are old-block predicates.
theorem false_each_implies_false_disj (r : Nat) (P : Nat → Prop)
    (h : ∀ i, i < r → ¬ P i) : ¬ (∃ i, i < r ∧ P i) := by
  rintro ⟨i,hi,hp⟩
  exact h i hi hp

theorem kpt_contradiction {F Bad : Nat → Prop} (r : Nat)
    (success : ∃ i, i < r ∧ (F i → ¬ Bad i))
    (fails : ∀ i, i < r → F i ∧ Bad i) : False := by
  obtain ⟨i,hi,hs⟩ := success
  exact hs (fails i hi).1 (fails i hi).2

#print axioms threshold_cross
#print axioms pullback_hardness
#print axioms disjoint_join_hardness
#print axioms false_each_implies_false_disj
#print axioms kpt_contradiction
end C1155
