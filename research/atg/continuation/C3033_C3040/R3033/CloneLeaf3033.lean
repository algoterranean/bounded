import Std
namespace R3033
def Horn (C : List (List Bool)) : Prop :=
  ∀ c∈C,(c.filter id).length≤1

def TwoCNF (C : List (List Bool)) : Prop :=
  ∀ c∈C,c.length≤2

theorem positive_triple_not_leaf (C : List (List Bool))
    (h : [true,true,true]∈C) : ¬(Horn C∨TwoCNF C) := by
  intro H
  rcases H with hh|ht
  · have he := hh _ h
    simp at he
  · have he := ht _ h
    simp at he

-- Surviving edge's three variables have pair IDs u,u,v.
-- If an endpoint pair is fixed, substitution leaves only one pair's
-- literals (or none), abstracting deletion of already-satisfied rows.
def residualPair (fixed : Nat→Bool) (u v : Nat) : List Nat :=
  [u,u,v].filter fun x=> !(fixed x)

theorem residual_one_pair (fixed : Nat→Bool) (u v : Nat)
    (h : fixed u=true ∨ fixed v=true) :
    ∀ x∈residualPair fixed u v,∀ y∈residualPair fixed u v,x=y := by
  intro x hx y hy
  rcases h with hu|hv
  · simp [residualPair,hu] at hx hy
    exact hx.1.trans hy.1.symm
  · simp [residualPair] at hx hy
    have hx0 : x=u := by
      rcases hx.1 with h|h
      · exact h
      · subst x; simp [hv] at hx
    have hy0 : y=u := by
      rcases hy.1 with h|h
      · exact h
      · subst y; simp [hv] at hy
    exact hx0.trans hy0.symm

theorem allowed_leaf_edges_fixed (C : List (List Bool))
    (fixed : Nat→Bool) (edge : Nat→Nat→Prop) (allowed : Horn C∨TwoCNF C)
    (kept : ∀ u v, edge u v→fixed u=false→fixed v=false→[true,true,true]∈C) :
    ∀ u v, edge u v→fixed u=true∨fixed v=true := by
  intro u v he
  cases hu : fixed u <;> cases hv : fixed v
  · exact False.elim (positive_triple_not_leaf C (kept u v he hu hv) allowed)
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem compiled_leaf_local (C : List (List Bool))
    (fixed : Nat→Bool) (edge : Nat→Nat→Prop) (allowed : Horn C∨TwoCNF C)
    (kept : ∀ u v, edge u v→fixed u=false→fixed v=false→[true,true,true]∈C) :
    ∀ u v,edge u v→∀ x, x∈residualPair fixed u v→
      ∀ y,y∈residualPair fixed u v→x=y := by
  intro u v he
  exact residual_one_pair fixed u v (allowed_leaf_edges_fixed C fixed edge allowed kept u v he)

#print axioms positive_triple_not_leaf
#print axioms residual_one_pair
#print axioms allowed_leaf_edges_fixed
#print axioms compiled_leaf_local
end R3033
