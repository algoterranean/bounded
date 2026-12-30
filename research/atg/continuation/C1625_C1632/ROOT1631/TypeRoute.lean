import Std
namespace ROOT1631

theorem represented_certificate_exists {X F : Type}
    (term : Nat → X) (generated : ∀ x, ∃ k, term k = x)
    (Cert : F → X → Prop) (complete : ∀ f, ∃ x, Cert f x)
    (f : F) : ∃ k, Cert f (term k) := by
  obtain ⟨x,hx⟩ := complete f
  obtain ⟨k,hk⟩ := generated x
  exact ⟨k, hk ▸ hx⟩

theorem disjoint_cert {F X : Type}
    (Val Neg : F → X → Prop)
    (sound : ∀ f c w, Neg f c → ¬ Val f w) (f : F) :
    ¬ ((∃ w, Val f w) ∧ ∃ c, Neg f c) := by
  rintro ⟨⟨w, hw⟩, ⟨c, hc⟩⟩
  exact sound f c w hc hw

theorem cap_separates (s c x t : Nat) (hs : 2 ≤ s)
    (ht : t ≤ s^c) (hx : s^(c+1) ≤ x) : x ≠ t := by
  intro h
  have hp : 0 < s^c := Nat.pow_pos (by omega)
  rw [h, Nat.pow_succ] at hx
  have hm : s^c < s^c*s := by
    have hh := Nat.mul_le_mul_left (s^c) hs
    omega
  omega

theorem multiplication_trace_prefix (s : Nat) (row : Nat → Nat)
    (h0 : row 0 = 1) (hstep : ∀ i, row (i+1) = row i * s) (i : Nat) :
    row i = s^i := by
  induction i with
  | zero => simpa using h0
  | succ i ih => rw [hstep, ih, Nat.pow_succ]

theorem isolate_by_prefix (s c last t : Nat) (row : Nat → Nat)
    (hs : 2 ≤ s) (h0 : row 0 = 1)
    (hstep : ∀ i, row (i+1) = row i*s)
    (hdom : row (c+1) ≤ last) (ht : t ≤ s^c) :
    last ≠ t := by
  rw [multiplication_trace_prefix s row h0 hstep] at hdom
  exact cap_separates s c last t hs ht hdom

#print axioms represented_certificate_exists
#print axioms disjoint_cert
#print axioms cap_separates
#print axioms multiplication_trace_prefix
#print axioms isolate_by_prefix
end ROOT1631
