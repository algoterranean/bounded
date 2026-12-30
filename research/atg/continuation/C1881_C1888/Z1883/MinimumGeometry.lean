import Std
namespace Z1883

def LexLess (a b : Nat → Bool) : Prop :=
  ∃ j, a j = false ∧ b j = true ∧ ∀ k, k < j → a k = b k

def OwnedLess (own : Nat → Nat) (i : Nat) (a b : Nat → Bool) : Prop :=
  ∃ j, own j = i ∧ a j = false ∧ b j = true ∧
       ∀ k, k < j → own k = i → a k = b k

/-- A strict global lex improvement has a genuine strict local improvement
    in the owner of its first differing raw coordinate. -/
theorem first_difference_owner (own : Nat → Nat) (a b : Nat → Bool)
    (h : LexLess a b) : ∃ i, OwnedLess own i a b := by
  obtain ⟨j,ha,hb,hpre⟩ := h
  exact ⟨own j,j,rfl,ha,hb,fun k hk _ => hpre k hk⟩

theorem no_global_improvement (own : Nat → Nat) (a b : Nat → Bool)
    (h : ∀ i, ¬ OwnedLess own i a b) : ¬ LexLess a b := by
  intro e
  obtain ⟨i,hi⟩ := first_difference_owner own a b e
  exact h i hi

def merge (owner : Nat → Bool) (a outer : Nat → Bool) (j : Nat) :=
  if owner j then a j else outer j

/-- Lexically smaller local representative stays smaller in any same
    disjoint continuation, even with interleaved global coordinate order. -/
theorem same_continuation (owner : Nat → Bool) (a b outer : Nat → Bool)
    (j : Nat) (hj : owner j = true) (ha : a j = false) (hb : b j = true)
    (hpre : ∀ k, k < j → owner k = true → a k = b k) :
    LexLess (merge owner a outer) (merge owner b outer) := by
  refine ⟨j,?_,?_,?_⟩
  · simp [merge,hj,ha]
  · simp [merge,hj,hb]
  · intro k hk
    cases ho : owner k
    · simp [merge,ho]
    · simp [merge,ho,hpre k hk ho]

/-- Equal syndrome continuation compatibility is independent of which
    lex-min representative was retained. -/
theorem syndrome_replacement (a b outer t : Nat) (h : a = b) :
    (a ^^^ outer = t) ↔ (b ^^^ outer = t) := by rw [h]

/-- A verified minimum certificate excludes an actual strictly smaller
    local witness through the exact comparator lift. -/
theorem less_projection {W C : Type} (Val : W → Prop)
    (Less : W → W → Prop) (CheckLess : W → C → Prop)
    (lift : W → W → C)
    (hLift : ∀ w z, Val z → Less z w → CheckLess w (lift w z))
    (w z : W) (hz : Val z) (h : Less z w) :
    CheckLess w (lift w z) := hLift w z hz h

#print axioms first_difference_owner
#print axioms no_global_improvement
#print axioms same_continuation
#print axioms syndrome_replacement
#print axioms less_projection
end Z1883
