import Std

namespace Measure2015

theorem fair_bet (c : Nat) (bet : Bool) :
    (if bet then 0 else c) + (if bet then 2*c else c) = 2*c := by
  cases bet <;> simp <;> omega

theorem fair_sum (a b a0 a1 b0 b1 : Nat)
    (ha : a0+a1 = 2*a) (hb : b0+b1 = 2*b) :
    (a0+b0)+(a1+b1) = 2*(a+b) := by omega

theorem cutoff_acceptance {X : Type} (trueMember : X → Prop)
    (actualAccepted : X → Nat → Prop)
    (sound : ∀ x t, actualAccepted x t → trueMember x)
    (x : X) (cap : Nat)
    (sim : ∃ t ≤ cap, actualAccepted x t) : trueMember x := by
  obtain ⟨t,_,ht⟩ := sim
  exact sound x t ht

theorem no_false_bet {X : Type} (L B : X → Prop)
    (sub : ∀ x, B x → L x) (x : X)
    (bet : B x) : L x := sub x bet

theorem honest_projection {X W : Type} (len : X → Nat)
    (valid : X → W → Prop) (L : X → Prop)
    (sound : ∀ x w, valid x w → L x)
    (n q : Nat) (x : X) (w : W)
    (hLen : len x = n^(q+1)) (hValid : valid x w) :
    L x ∧ len x = n^(q+1) := ⟨sound x w hValid,hLen⟩

theorem distinct_output_length {X : Type} (len : X → Nat)
    (x y : X) (m n : Nat) (hx : len x = m) (hy : len y = n)
    (h : m ≠ n) : x ≠ y := by
  intro eq
  subst y
  exact h (hx.symm.trans hy)

theorem successful_account_dominates (a b bound : Nat)
    (ha : bound ≤ a) : bound ≤ a+b := by omega

#print axioms fair_bet
#print axioms fair_sum
#print axioms cutoff_acceptance
#print axioms no_false_bet
#print axioms honest_projection
#print axioms distinct_output_length
#print axioms successful_account_dominates
end Measure2015
