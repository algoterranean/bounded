import Std
namespace Root2023

theorem power_injective (a b q : Nat) (h : a^(q+1)=b^(q+1)) : a=b := by
  rcases Nat.lt_trichotomy a b with ha | he | hb
  · have hl : a^(q+1) < b^(q+1) := Nat.pow_lt_pow_left ha (Nat.succ_ne_zero q)
    omega
  · exact he
  · have hl : b^(q+1) < a^(q+1) := Nat.pow_lt_pow_left hb (Nat.succ_ne_zero q)
    omega

theorem distinct_length {X : Type} (len : X → Nat) (a b : X) (m n q : Nat)
  (ha : len a = m^(q+1)) (hb : len b = n^(q+1)) (h : m ≠ n) : a ≠ b := by
  intro e
  subst b
  exact h (power_injective m n q (ha.symm.trans hb))

theorem common_omission {W : Type} (H : W → Prop) (Val : Nat → W → Prop)
  (h : ∀ q w, H w → ¬ Val q w) : ∀ q, ¬ ∃ w, H w ∧ Val q w := by
  intro q hex
  obtain ⟨w,hw,hv⟩ := hex
  exact h q w hw hv

theorem strict_hull {W : Type} (H J : W → Prop) (Val : W → Prop)
  (sub : ∀ w, H w → J w) (missing : ∀ w, H w → ¬ Val w)
  (new : ∃ w, J w ∧ Val w) :
  (∀ w, H w → J w) ∧ ∃ w, J w ∧ ¬ H w := by
  refine ⟨sub,?_⟩
  obtain ⟨w,hj,hv⟩ := new
  exact ⟨w,hj,fun hh => missing w hh hv⟩

theorem monotone_union {W : Type} (H : Nat → W → Prop)
  (all : ∀ q, ∃ w, H q w) : ∀ q : Nat, ∃ w, ∃ k, H k w := by
  intro q
  obtain ⟨w,hw⟩ := all q
  exact ⟨w,q,hw⟩

#print axioms power_injective
#print axioms distinct_length
#print axioms common_omission
#print axioms strict_hull
#print axioms monotone_union
end Root2023
