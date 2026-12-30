import Std
namespace ATG.Saturation2574

-- A terminal history is positively or negatively checked; bound statements
-- are the actual external compact reader/length limits abstracted to Nat.
-- Saturation is explicitly an ambient-model hypothesis, not proved by Lean.
theorem bounded_terminal_of_decider {X : Type} (T : Nat → X → Bool → Prop)
    (S : X → Prop)
    (dec : ∀ x, (∃ j, T j x true ∧ S x) ∨ (∃ j, T j x false ∧ ¬ S x))
    (sat : (∀ x, ∃ j, T j x true ∨ T j x false) →
      ∃ j, ∀ x, T j x true ∨ T j x false) :
    ∃ J, ∀ x, T J x true ∨ T J x false := by
  apply sat
  intro x
  rcases dec x with ⟨j,h,_⟩ | ⟨j,h,_⟩
  · exact ⟨j,Or.inl h⟩
  · exact ⟨j,Or.inr h⟩

theorem bounded_yes_iff {X : Type} (T : Nat → X → Bool → Prop)
    (S : X → Prop) (J : Nat)
    (uniform : ∀ x, T J x true ∨ T J x false)
    (unique : ∀ i j x, ¬ (T i x true ∧ T j x false))
    (dec : ∀ x, (∃ j,T j x true ∧ S x) ∨ (∃ j,T j x false ∧ ¬ S x)) :
    ∀ x, T J x true ↔ S x := by
  intro x
  constructor
  · intro ht
    rcases dec x with ⟨j,h,hs⟩ | ⟨j,h,_⟩
    · exact hs
    · exact False.elim (unique J j x ⟨ht,h⟩)
  · intro hs
    rcases uniform x with ht | hf
    · exact ht
    · rcases dec x with ⟨j,h,_⟩ | ⟨_,_,hn⟩
      · exact False.elim (unique j J x ⟨h,hf⟩)
      · exact False.elim (hn hs)

theorem bounded_witness_contradiction {X : Type} (T : Nat → X → Bool → Prop)
    (W : Nat → X → Prop) (S : X → Prop)
    (ws : ∀ x, S x ↔ ∃ k, W k x)
    (uniformT : ∃ J, ∀ x, T J x true ∨ T J x false)
    (satW : ∀ J, (∀ x, T J x true → ∃ k, W k x) →
      ∃ k, ∀ x, T J x true → W k x)
    (unique : ∀ i j x, ¬ (T i x true ∧ T j x false))
    (dec : ∀ x, (∃ j,T j x true ∧ S x) ∨ (∃ j,T j x false ∧ ¬ S x))
    (escalate : ∀ k, ∃ x, S x ∧ ¬ W k x) : False := by
  obtain ⟨J,hJ⟩ := uniformT
  have hy := bounded_yes_iff T S J hJ unique dec
  obtain ⟨k,hk⟩ := satW J (fun x ht => (ws x).mp ((hy x).mp ht))
  obtain ⟨x,hs,hn⟩ := escalate k
  exact hn (hk x ((hy x).mpr hs))

#print axioms bounded_terminal_of_decider
#print axioms bounded_yes_iff
#print axioms bounded_witness_contradiction
end ATG.Saturation2574
