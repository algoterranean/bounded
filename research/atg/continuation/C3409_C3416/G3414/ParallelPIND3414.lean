import Std.Tactic
namespace ParallelPIND3414

-- These are the logical consequences of true universal-open Skolem clauses.
theorem existsTruth {α : Type} (B R : α → Prop) (T : Bool) (w : α)
    (hpos : T = true → B w ∧ R w)
    (hneg : ∀ y, B y → R y → T = true) :
    T = true ↔ ∃ y, B y ∧ R y := by
  constructor
  · intro h; exact ⟨w,hpos h⟩
  · rintro ⟨y,hb,hr⟩; exact hneg y hb hr

theorem allTruth {α : Type} (B R : α → Prop) (T : Bool) (bad : α)
    (hpos : ∀ y, T = true → B y → R y)
    (hneg : T = false → B bad ∧ ¬R bad) :
    T = true ↔ ∀ y, B y → R y := by
  constructor
  · intro h y hb; exact hpos y h hb
  · intro h
    cases ht : T
    · obtain ⟨hb,hr⟩:=hneg ht
      exact False.elim (hr (h bad hb))
    · rfl

-- Polynomial-length vector as an explicit finite sequence of signs.
theorem boundary (T : Nat → Bool) (k : Nat)
    (h0 : T 0 = true) (hk : T k = false) :
    ∃ i, i < k ∧ T i = true ∧ T (i+1) = false := by
  induction k with
  | zero => simp_all
  | succ k ih =>
    cases h : T k
    · obtain ⟨i, hi, hti, hnext⟩:=ih h
      exact ⟨i,by omega,hti,hnext⟩
    · exact ⟨k,by omega,h,hk⟩

-- In any structure with the universal selector identity and truth-equivalence,
-- PIND on the old predicate follows; actual chain generation is external FP.
theorem pindOfSelector {α : Type} (zero : α) (half sel : α → α)
    (T : α → Bool) (R : α → Prop) (hT : ∀ x, T x = true ↔ R x)
    (hsel : ∀ x, T zero = true → T x = false →
      T (half (sel x)) = true ∧ T (sel x) = false)
    (h0 : R zero) (hstep : ∀ x, R (half x) → R x) :
    ∀ x, R x := by
  intro x
  apply (hT x).mp
  cases h : T x
  · obtain ⟨hp,hc⟩:=hsel x ((hT zero).mpr h0) h
    have hc' := (hT (sel x)).mpr (hstep _ ((hT _).mp hp))
    rw [hc] at hc'
    contradiction
  · rfl

-- Finite oracle batch is determined by its actual query/answer list, not
-- by intermediate oracle answers during query compilation.
theorem batchExact {α β γ : Type} (qs : List α) (oracle : α → β)
    (ans : List β) (post : List β → γ)
    (h : ans = qs.map oracle) : post ans = post (qs.map oracle) := by
  rw [h]

#print axioms existsTruth
#print axioms allTruth
#print axioms boundary
#print axioms pindOfSelector
#print axioms batchExact
end ParallelPIND3414
