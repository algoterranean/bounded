import Std
namespace D1938

-- Long-clause choices give an actual witness-preserving finite branch.
theorem hit_long_clause (trueLit : α → Prop) (C : List α)
    (chosen : α) (hc : chosen ∈ C) (hv : trueLit chosen) :
    ∃ x ∈ C, trueLit x := ⟨chosen,hc,hv⟩

theorem all_clause_merge (sat : α → Prop) (short long : List α)
    (hs : ∀ c ∈ short, sat c) (hl : ∀ c ∈ long, sat c) :
    ∀ c ∈ short ++ long, sat c := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact hs c h
  · exact hl c h

theorem exact_component_budget (cheap : α → Prop) (positive solved : Prop)
    (blocks : List α) (complete : positive → (∀ x ∈ blocks, cheap x) → solved)
    (hp : positive) (hn : ¬solved) : ¬ (∀ x ∈ blocks, cheap x) := by
  intro h
  exact hn (complete hp h)

theorem square_floor (v b raw : Nat) (h : b ≤ v) (len : v*v ≤ raw) : b*b ≤ raw :=
  Nat.le_trans (Nat.mul_le_mul h h) len

#print axioms hit_long_clause
#print axioms all_clause_merge
#print axioms exact_component_budget
#print axioms square_floor
end D1938
