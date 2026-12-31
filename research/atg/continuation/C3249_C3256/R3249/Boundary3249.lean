import Std
namespace ATG.Boundary3249

def Above (feasible : Nat → Prop) (z : Nat) : Prop :=
  ∃ a, feasible a ∧ z ≤ a

theorem threshold_adjacent (feasible : Nat → Prop) (z : Nat)
    (h : Above feasible z) (hn : ¬Above feasible (z+1)) :
    feasible z ∧ ∀ a, feasible a → a ≤ z := by
  obtain ⟨a,ha,hza⟩ := h
  have top : ∀ b, feasible b → b ≤ z := by
    intro b hb
    by_cases h : b ≤ z
    · exact h
    · exact False.elim (hn ⟨b,hb,by omega⟩)
  have he : a=z := by have := top a ha; omega
  exact ⟨he ▸ ha, top⟩

theorem maximal_truth {α : Type} (score : α → Nat)
    (Feasible Truthful : α → Prop)
    (improve : ∀ a, Feasible a → ¬Truthful a →
      ∃ b, Feasible b ∧ score a < score b)
    (a : α) (ha : Feasible a)
    (hm : ∀ b, Feasible b → score b ≤ score a) : Truthful a := by
  apply Classical.byContradiction
  intro h
  obtain ⟨b,hb,hs⟩ := improve a ha h
  exact (Nat.not_lt_of_ge (hm b hb)) hs

theorem midpoint_inside (lo hi : Nat) (h : lo+1 < hi) :
    lo < (lo+hi)/2 ∧ (lo+hi)/2 < hi := by omega

theorem midpoint_shrink (lo hi : Nat) (h : lo+1 < hi) :
    (lo+hi)/2-lo < hi-lo ∧ hi-(lo+hi)/2 < hi-lo := by
  have := midpoint_inside lo hi h
  omega

theorem midpoint_invariant (A : Nat → Prop) (lo hi : Nat)
    (h : lo+1 < hi) (hp : A lo) (hn : ¬ A hi) :
    (A ((lo+hi)/2) ∧ ¬ A hi) ∨ (A lo ∧ ¬ A ((lo+hi)/2)) := by
  classical
  by_cases hm : A ((lo+hi)/2)
  · exact Or.inl ⟨hm,hn⟩
  · exact Or.inr ⟨hp,hm⟩

#print axioms threshold_adjacent
#print axioms maximal_truth
#print axioms midpoint_inside
#print axioms midpoint_shrink
#print axioms midpoint_invariant
end ATG.Boundary3249
