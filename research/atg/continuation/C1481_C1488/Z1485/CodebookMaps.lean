import Std
namespace Z1485

theorem unique_near_decode {X L : Type} (dist : X → X → Nat)
    (code : L → X) (n r : Nat) (small : 2*r < n)
    (separation : ∀ a b, a ≠ b → n ≤ dist (code a) (code b))
    (tri : ∀ x a b, dist (code a) (code b) ≤ dist x (code a) + dist x (code b))
    (x : X) (a b : L) (ha : dist x (code a) ≤ r) (hb : dist x (code b) ≤ r) : a = b := by
  by_cases h : a = b
  · exact h
  · have hs := separation a b h
    have ht := tri x a b
    omega

theorem different_decode_rank_gap (n r da db dab : Nat)
    (ha : da ≤ r) (hb : db ≤ r) (h : n ≤ da+dab+db) :
    n ≤ dab+2*r := by omega

theorem identical_decoded_inputs {X L O I : Type}
    (dec : X → L) (f : (I → L) → O) (x y : I → X)
    (h : ∀ i, dec (x i) = dec (y i)) : f (fun i => dec (x i)) = f (fun i => dec (y i)) := by
  exact congrArg f (funext h)

theorem finite_decoding_equation {V L : Type} (dec : V → L) (a b : V)
    (h : dec a = dec b) : ∃ label, dec a = label ∧ dec b = label :=
  ⟨dec a,rfl,h.symm⟩

theorem clean_block_from_budget {I : Type} (good : I → Prop)
    (total bad : Nat) (h : bad < total)
    (allbad : (∀ i, ¬ good i) → total ≤ bad) : ∃ i, good i := by
  classical
  by_cases hs : ∃ i, good i
  · exact hs
  · have hnone : ∀ i, ¬ good i := by
      intro i hi
      exact hs ⟨i,hi⟩
    have q := allbad hnone
    omega

#print axioms unique_near_decode
#print axioms different_decode_rank_gap
#print axioms identical_decoded_inputs
#print axioms finite_decoding_equation
#print axioms clean_block_from_budget
end Z1485
