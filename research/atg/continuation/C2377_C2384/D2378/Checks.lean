import Std
namespace D2378
-- Exact local CNF for prefix disjunction, first one or subsequent gate.
theorem first_gate (l z : Bool) :
  ((!l || z) && (l || !z)) = true ↔ z = l := by decide +revert

theorem or_gate (l p z : Bool) :
  ((!l || z) && (!p || z) && (l || p || !z)) = true ↔ z = (l || p) := by decide +revert

-- The two padding strings consist entirely of actual tautological clauses.
theorem pad_first (x : Bool) : (x || !x) = true := by cases x <;> decide
theorem pad_second (x : Bool) : (x || !x || x) = true := by cases x <;> decide

theorem pad_arithmetic (r : Nat) (hr : 77 ≤ r) :
  ∃ a b : Nat, b < 8 ∧ r = 8*a + 11*b := by
  let b := (3*r)%8
  have hb : b < 8 := Nat.mod_lt _ (by decide)
  have hmod : r%8 = (11*b)%8 := by
    dsimp [b]
    omega
  have hle : 11*b ≤ r := by omega
  refine ⟨(r-11*b)/8,b,hb,?_⟩
  omega

-- At most seven literal contributions and six framing tokens per emitted block.
theorem residual_budget (n l : Nat) (h : l ≤ 7*(2*n+4)+6) :
  77 ≤ 32*(n+2)+96-l := by omega

-- Chosen representative is common to equal IDs, even if position space sparse.
theorem rep_transport {I : Type} (id : Nat → I) (rep : Nat → Nat)
    (h : ∀ i j, id i = id j → rep i = rep j)
    (x : Nat → Bool) (i j : Nat) (he : id i = id j) :
    x (rep i) = x (rep j) := congrArg x (h i j he)

theorem equal_key_support {I : Type} (id : Nat → I) (rep : Nat → Nat)
    (h : ∀ i, id (rep i) = id i) (i j : Nat) (he : rep i = rep j) :
    id i = id j := by rw [← h i, ← h j,he]

#print axioms first_gate
#print axioms or_gate
#print axioms pad_first
#print axioms pad_second
#print axioms pad_arithmetic
#print axioms residual_budget
#print axioms rep_transport
#print axioms equal_key_support
end D2378
