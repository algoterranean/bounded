import Std
namespace R1865

-- The supplied length parameter is the represented sharply bounded carrier.
theorem prefixPack {C : Type} (good : Nat → C → Prop) (n : Nat)
    (base : ∃ c, good 0 c)
    (append : ∀ j c, j < n → good j c → ∃ c', good (j+1) c') :
    ∀ j, j ≤ n → ∃ c, good j c := by
  intro j
  induction j with
  | zero => intro _; exact base
  | succ j ih =>
    intro hj
    obtain ⟨c,hc⟩ := ih (by omega)
    exact append j c (by omega) hc

-- Distinguish length induction from successor induction over unrestricted values.
theorem lengthStep {C : Type} (good : Nat → C → Prop) (n a b : Nat)
    (ha : ∃ c, good (min a n) c)
    (hs : b = a + 1 ∨ b = a)
    (append : ∀ j c, j < n → good j c → ∃ c', good (j+1) c') :
    ∃ c, good (min b n) c := by
  obtain ⟨c,hc⟩ := ha
  rcases hs with h | h
  · subst b
    by_cases han : a < n
    · have hm : min a n = a := Nat.min_eq_left (by omega)
      have hm' : min (a+1) n = a+1 := Nat.min_eq_left (by omega)
      rw [hm] at hc
      rw [hm']
      exact append a c han hc
    · have hm : min a n = n := Nat.min_eq_right (by omega)
      have hm' : min (a+1) n = n := Nat.min_eq_right (by omega)
      rw [hm] at hc
      rw [hm']
      exact ⟨c,hc⟩
  · subst b
    exact ⟨c,hc⟩

theorem onePindInstance {C : Type} (good : Nat → C → Prop)
    (len half : Nat → Nat) (n carrier : Nat)
    (h0 : len 0 = 0)
    (hstep : ∀ x, len x = len (half x) + 1 ∨ len x = len (half x))
    (hbound : n ≤ len carrier)
    (base : ∃ c, good 0 c)
    (append : ∀ j c, j < n → good j c → ∃ c', good (j+1) c')
    (onlyPind : (∃ c, good (min (len 0) n) c) →
      (∀ x, (∃ c, good (min (len (half x)) n) c) →
        ∃ c, good (min (len x) n) c) →
      ∀ x, ∃ c, good (min (len x) n) c) :
    ∃ c, good n c := by
  have hb : ∃ c, good (min (len 0) n) c := by simpa [h0] using base
  have ht := onlyPind hb (fun x hx => lengthStep good n (len (half x)) (len x) hx (hstep x) append) carrier
  simpa [Nat.min_eq_right hbound] using ht

theorem signedPackBit {I W S : Type} (sat : I → W → Prop) (neg : I → S → Prop)
    (safe : ∀ i s, neg i s → ∀ w, ¬sat i w)
    (_evidence : ∀ i, (∃ w, sat i w) ∨ (∃ s, neg i s))
    (bit : I → Bool) (pack : ∀ i, (bit i = true ∧ ∃ w, sat i w) ∨
                                   (bit i = false ∧ ∃ s, neg i s)) :
    ∀ i, bit i = true ↔ ∃ w, sat i w := by
  intro i
  rcases pack i with ⟨hb,hw⟩ | ⟨hb,⟨s,hs⟩⟩
  · exact ⟨fun _ => hw, fun _ => hb⟩
  · rw [hb]
    constructor
    · intro h; contradiction
    · intro h
      obtain ⟨w,hw⟩ := h
      exact False.elim (safe i s hs w hw)

#print axioms prefixPack
#print axioms lengthStep
#print axioms onePindInstance
#print axioms signedPackBit
end R1865
