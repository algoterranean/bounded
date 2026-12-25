import Std
/-! Abstract finite transcript invariants used in PI-183 and L325.
    This is not a formalization of the connectivity switching lemma, circuit
    encoding, arithmetic polynomial degree bounds or SAT independence. -/
namespace ATGExceptional

theorem transcriptUnique (n : Nat) (gate : Nat → (Nat → Bool) → Bool)
    (causal : ∀ j a b, (∀ i, i < j → a i = b i) → gate j a = gate j b)
    (a b : Nat → Bool)
    (ha : ∀ j, j < n → a j = gate j a)
    (hb : ∀ j, j < n → b j = gate j b) :
    ∀ j, j < n → a j = b j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    calc
      a j = gate j a := ha j hj
      _ = gate j b := causal j a b (fun i hi => ih i hi (Nat.lt_trans hi hj))
      _ = b j := (hb j hj).symm

theorem verifiedChoiceExists {I A : Type} (candidates : I → A)
    (valid : A → Prop) (actual : I) (h : valid (candidates actual)) :
    ∃ j : I, valid (candidates j) :=
  ⟨actual, h⟩

#print axioms transcriptUnique
#print axioms verifiedChoiceExists
end ATGExceptional
