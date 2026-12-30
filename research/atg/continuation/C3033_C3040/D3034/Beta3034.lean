import Std
namespace ATG.Beta3034

-- Pure arithmetic collection logical kernel: witnesses contain an
-- actual cap and a bounded computation certificate. Collection bounds
-- the numerical pair, so an explicit larger word caps every key.
theorem collected_caps {X C : Type}
    (legal : X → Prop) (T : X → C → Prop)
    (cert : X → C → Nat → Prop) (size : C → Nat)
    (sound : ∀ x b p, cert x b p → T x b)
    (dom : ∀ x b p, cert x b p → size b ≤ p)
    (W : Nat) (h : ∀ x, legal x → ∃ b p, p≤W ∧ cert x b p) :
    ∀ x, legal x → ∃ b, T x b ∧ size b≤W := by
  intro x hx
  obtain ⟨b,p,hp,hc⟩ := h x hx
  exact ⟨b,sound x b p hc,Nat.le_trans (dom x b p hc) hp⟩

theorem one_common_cap {X C : Type}
    (legal : X → Prop) (T : X → C → Prop) (len : C → Nat)
    (mono : ∀ x b c, len b≤len c → T x b → T x c)
    (W : Nat) (big : C) (hbig : W≤len big)
    (h : ∀ x, legal x → ∃ b, T x b ∧ len b≤W) :
    ∀ x, legal x → T x big := by
  intro x hx
  obtain ⟨b,hb,hs⟩ := h x hx
  exact mono x b big (Nat.le_trans hs hbig) hb

-- CRT beta modulus arithmetic: each modulus greater than the stored
-- entry, so its prescribed residue is its actual numeral.
def betaMod (C i : Nat) : Nat := 1+(i+1)*C

theorem beta_value (C i a B : Nat) (h : a<C)
    (hres : B % betaMod C i = a) :
    a < betaMod C i ∧ B % betaMod C i = a := by
  constructor
  · exact Nat.lt_of_lt_of_le h (by
      simp [betaMod,Nat.add_mul]
      omega)
  · exact hres

#print axioms collected_caps
#print axioms one_common_cap
#print axioms beta_value
end ATG.Beta3034
