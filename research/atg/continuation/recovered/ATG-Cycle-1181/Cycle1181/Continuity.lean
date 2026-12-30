import Std
set_option autoImplicit false
namespace Cycle1181

-- Finite coordinate version of the modulus/cutoff guarantee.
theorem bounded_search_exact {F W : Type} (V : F → W → Prop)
    (costF : F → Nat) (costW : W → Nat) (f : F) (b r : Nat)
    (hb : costF f ≤ b)
    (modulus : ∀ y, costF y ≤ b → (∃ w, V y w) →
       ∃ w, V y w ∧ costW w ≤ r) :
    (∃ w, V f w) ↔ (∃ w, V f w ∧ costW w ≤ r) := by
  constructor
  · exact modulus f hb
  · rintro ⟨w,hw,_⟩
    exact ⟨w,hw⟩

-- A late eligible stage is selected when any fixed stage is eligible.
theorem late_stage (J j : Nat) (eligible : Nat → Prop)
    (maximal : ∀ i, eligible i → i ≤ J)
    (hj : eligible j) : j ≤ J := maximal j hj

theorem monotone_budget (b r : Nat → Nat)
    (decB : ∀ i j, i ≤ j → b j ≤ b i)
    (decR : ∀ i j, i ≤ j → r j ≤ r i)
    (i j : Nat) (h : i ≤ j) : b j + r j ≤ b i + r i := by
  exact Nat.add_le_add (decB i j h) (decR i j h)

-- For a late stage the resource fractions can simultaneously be small.
theorem late_fraction (d i j a b : Nat) (hi : 0 < i)
    (hj : i ≤ j) (ha : a ≤ d / j) (hb : b ≤ d / j) :
    a+b ≤ 2*(d/i) := by
  have hd : d/j ≤ d/i := Nat.div_le_div_left (by exact hj) hi
  omega

theorem fits_clock (n d t : Nat) (h : t ≤ 2^d) :
    t ≤ (n+2)^d :=
  Nat.le_trans h (Nat.pow_le_pow_left (by omega) d)

theorem correct_polarity {F W : Type} (V : F → W → Prop)
    (sat : F → Prop) (decision : F → Bool)
    (exactSat : ∀ f, sat f ↔ ∃ w, V f w)
    (exactDec : ∀ f, decision f = true ↔ sat f) :
    ∀ f w, decision f = false → ¬ V f w := by
  intro f w hn hw
  have hs := (exactDec f).2 ((exactSat f).2 ⟨w,hw⟩)
  simp [hn] at hs

#print axioms bounded_search_exact
#print axioms late_stage
#print axioms monotone_budget
#print axioms late_fraction
#print axioms fits_clock
#print axioms correct_polarity
end Cycle1181
