import Std
namespace TrackA.Parity

-- A product frequency within D changes of a strict winner
-- still has smaller weight than each specified nontrivial translate.
theorem margin (w shifted z other D : Nat)
    (gap : w + 2 * D < shifted) (near : z ≤ w + D)
    (moved : shifted ≤ other + D) : z < other := by
  omega

theorem disjoint (w shifted w' shifted' z z' D : Nat)
    (gap : w + 2 * D < shifted) (near : z ≤ w + D)
    (moved : shifted ≤ z' + D)
    (gap' : w' + 2 * D < shifted') (near' : z' ≤ w' + D)
    (moved' : shifted' ≤ z + D) : False :=
  Nat.lt_asymm (margin w shifted z z' D gap near moved)
    (margin w' shifted' z' z D gap' near' moved')

theorem block_cost (changes : List Nat) (g : Nat)
    (paid : ∀ c ∈ changes, g ≤ c) :
    changes.length * g ≤ changes.sum := by
  induction changes with
  | nil => simp
  | cons a t ih =>
    have head := paid a (by simp)
    have tail := ih (by
      intro c hc
      exact paid c (by simp [hc]))
    simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem token_padding (g : Nat) (h : 77 ≤ g) :
    ∃ u v : Nat, v < 8 ∧ g = 8 * u + 11 * v := by
  refine ⟨(g - 11 * ((3 * g) % 8)) / 8, (3 * g) % 8, ?_, ?_⟩ <;> omega

#print axioms margin
#print axioms disjoint
#print axioms block_cost
#print axioms token_padding
end TrackA.Parity
