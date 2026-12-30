import Std
namespace Z2531

/-- Abstract persistence of existential closure from proof certificates.
No encoding/compiler claim is made by this lemma itself. -/
theorem persistentReflection {Q : Type} (inner outer refuted : Q → Prop)
    (complete : ∀ q, inner q ∨ refuted q)
    (sound : ∀ q, refuted q → ¬ outer q)
    (upward : ∀ q, inner q → outer q) :
    ∀ q, inner q ↔ outer q := by
  intro q
  constructor
  · exact upward q
  · intro ho
    rcases complete q with hi | hr
    · exact hi
    · exact False.elim (sound q hr ho)

theorem predecessorClosed {E : Type} {Pos Neg : E → Nat → Prop}
    (forbidden : ∀ e i, ¬ (Pos e i ∧ Neg e (i+1)))
    (completion : ∀ e i, ¬ Neg e i → Neg e (i+1) →
       ∃ e', Pos e' i ∧ Neg e' (i+1))
    (e : E) (i : Nat) (hi : Neg e (i+1)) : Neg e i := by
  classical
  by_cases hn : Neg e i
  · exact hn
  · obtain ⟨e',hp,hn'⟩ := completion e i hn hi
    exact False.elim (forbidden e' i ⟨hp,hn'⟩)

/-- No old sign can lie on the wrong side of an ambient undecided index. -/
theorem gapLocation {Pos Neg : Nat → Prop}
    (posDown : ∀ i j, i≤j → Pos j → Pos i)
    (negUp : ∀ i j, i≤j → Neg i → Neg j)
    (k : Nat) (hp : ¬ Pos k) (hn : ¬ Neg k) :
    (∀ j, Pos j → j<k) ∧ (∀ j, Neg j → k<j) := by
  constructor
  · intro j hj
    by_cases h : j<k
    · exact h
    · exact False.elim (hp (posDown k j (by omega) hj))
  · intro j hj
    by_cases h : k<j
    · exact h
    · exact False.elim (hn (negUp j k (by omega) hj))

/-- This is exterior finite iteration only, not internal induction in a PV model. -/
theorem finitePredecessors (Neg : Nat → Prop)
    (prev : ∀ i, Neg (i+1) → Neg i) (i n : Nat)
    (h : Neg (i+n)) : Neg i := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih
    exact prev (i+n) h

/-- Actual proof frontier: in the absence of a signed adjacent pair, an
unrefuted predecessor cannot sit below a refuted successor. Here cap is fixed. -/
theorem capEscape {Proof : Nat → Nat → Prop} {i c : Nat}
    (frontier : ∀ p≤c, ¬ Proof i p)
    (predecessor : ∃ q, Proof i q) :
    ∃ q, c<q ∧ Proof i q := by
  obtain ⟨q,hq⟩ := predecessor
  refine ⟨q,?_,hq⟩
  by_cases h : c<q
  · exact h
  · exact False.elim (frontier q (by omega) hq)

/-- The total family reservoir must cover invalid receipts too. -/
theorem totalizedPredecessor {I Q : Type} (valid : I → Prop)
    (witness : I → Q → Prop) (dummy : Q)
    (exist : ∀ i, valid i → ∃ q, witness i q) :
    ∀ i, ∃ q, (valid i → witness i q) := by
  classical
  intro i
  by_cases h : valid i
  · obtain ⟨q,hq⟩ := exist i h
    exact ⟨q,fun _ => hq⟩
  · exact ⟨dummy,fun hi => False.elim (h hi)⟩

/-- A realized strict gap between cofinal old sides cannot belong to old
domain when these two old signs are complete. -/
theorem gapNotOld {I : Type} (old positive negative : I → Prop)
    (complete : ∀ i, old i → positive i ∨ negative i)
    (i : I) (hp : ¬ positive i) (hn : ¬ negative i) : ¬ old i := by
  intro ho
  rcases complete i ho with h | h
  · exact hp h
  · exact hn h

#print axioms persistentReflection
#print axioms predecessorClosed
#print axioms gapLocation
#print axioms finitePredecessors
#print axioms capEscape
#print axioms totalizedPredecessor
#print axioms gapNotOld
end Z2531
