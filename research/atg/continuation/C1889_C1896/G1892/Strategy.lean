import Std
namespace G1892

/-- Every actual contradiction to an issued record descends to a
protected base unless an earlier issued literal is contradicted first. -/
theorem descent_to_prefix (bad : Nat → Prop) (prefixBad : Prop)
    (step : ∀ i, bad i → prefixBad ∨ ∃ j, j < i ∧ bad j)
    (i : Nat) (h : bad i) : prefixBad := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases step i h with hb|⟨j,hj,hbad⟩
    · exact hb
    · exact ih j hj hbad

/-- Good coverage of demand records plus learner winning entails an
actual conflicting safety challenge. -/
theorem conflict_required (Q : Type) (Genuine : Q → Prop)
    (isConflict : Q → Prop) (Covered : Q → Prop)
    (played : List Q)
    (winning : ∃ q ∈ played, ¬ Genuine q)
    (coverage : ∀ q ∈ played, Covered q)
    (onlyConflict : ∀ q, Covered q → ¬ Genuine q → isConflict q) :
    ∃ q ∈ played, isConflict q ∧ ¬ Genuine q := by
  obtain ⟨q,hq,hbad⟩ := winning
  exact ⟨q,hq,onlyConflict q (coverage q hq) hbad,hbad⟩

/-- A single full coherent, genuine play refutes the universal winning
claim about that learner. -/
theorem passing_trace (Q : Type) (Good : Q → Prop) (trace : List Q)
    (hp : ∀ q ∈ trace, Good q) :
    ¬ ∃ q ∈ trace, ¬ Good q := by
  intro h; obtain ⟨q,hq,hb⟩:=h; exact hb (hp q hq)

/-- New q-safe extension can settle a new demand without destroying
any actual earlier response checked by an open preservation relation. -/
theorem extension_keeps_prefix {A : Type} (Old New : A → Prop)
    (pres : ∀ a, Old a → New a) (hist : List A)
    (h : ∀ a ∈ hist, Old a) : ∀ a ∈ hist, New a :=
  fun a ha => pres a (h a ha)

#print axioms descent_to_prefix
#print axioms conflict_required
#print axioms passing_trace
#print axioms extension_keeps_prefix
end G1892
