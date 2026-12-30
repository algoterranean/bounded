import Std
namespace L1777

theorem noBackwardErase (Earlier : Nat → Nat → Prop) (desc : Nat → Nat → Prop)
    (h : ∀ a b, desc a b → Earlier a b) (a b : Nat) (e : desc a b) : Earlier a b := h a b e

theorem localNonceMargin (W L n : Nat) (h : n + 2 + W ≤ L) : W + n + 1 < L := by omega

theorem replayClosed (edge : Nat → Nat → Prop) (desc : Nat → Nat → Prop)
    (h : ∀ a b c, desc a b → edge b c → desc a c) (a b c : Nat)
    (hc : ¬ desc a c) (e : edge b c) : ¬ desc a b := by
  intro hb
  exact hc (h a b c hb e)

theorem lexicalPromotion (pre suf : List Bool) :
    (pre ++ [false] ++ suf) ≠ (pre ++ [true] ++ suf) := by
  intro h
  have hh : pre ++ (false :: suf) = pre ++ (true :: suf) := by
    simpa [List.append_assoc] using h
  have h' := List.append_cancel_left hh
  cases h'

theorem prefixBudget (W L n : Nat) (h : L = n + 2 + W) (w : Nat) (hw : w ≤ W) : w + n + 1 < L := by omega

#print axioms noBackwardErase
#print axioms localNonceMargin
#print axioms replayClosed
#print axioms lexicalPromotion
#print axioms prefixBudget
end L1777
