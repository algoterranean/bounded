import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Z2731

def Downward (J : ℕ → Prop) : Prop :=
  ∀ {a b}, a ≤ b → J b → J a

def PolyCore (J : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ k : ℕ, J ((n+2)^k)

theorem core_downward {J : ℕ → Prop} (hJ : Downward J)
    {a b : ℕ} (hab : a ≤ b) (hb : PolyCore J b) : PolyCore J a := by
  intro k
  exact hJ (Nat.pow_le_pow_left (by omega) k) (hb k)

theorem anchor_paid {J : ℕ → Prop} (hJ : Downward J)
    {n : ℕ} (h : PolyCore J n) : J n :=
  hJ (by norm_num) (h 1)

theorem core_add {J : ℕ → Prop} (hJ : Downward J)
    {a b : ℕ} (ha : PolyCore J a) (hb : PolyCore J b) :
    PolyCore J (a+b) := by
  intro k
  by_cases hab : a ≤ b
  · apply hJ _ (hb (2*k))
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    nlinarith
  · apply hJ _ (ha (2*k))
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    nlinarith

theorem core_mul {J : ℕ → Prop} (hJ : Downward J)
    {a b : ℕ} (ha : PolyCore J a) (hb : PolyCore J b) :
    PolyCore J (a*b) := by
  intro k
  by_cases hab : a ≤ b
  · apply hJ _ (hb (2*k))
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    have hh : a*b ≤ b*b := Nat.mul_le_mul_right b hab
    nlinarith
  · apply hJ _ (ha (2*k))
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    have hh : a*b ≤ a*a := Nat.mul_le_mul_left a (by omega)
    nlinarith

theorem linear_window_cost {start req out C c : ℕ}
    (hreq : req ≤ C*start) (hout : start ≤ out) :
    req^c ≤ C^c*out^c := by
  rw [← mul_pow]
  exact Nat.pow_le_pow_left
    (hreq.trans (Nat.mul_le_mul_left C hout)) c

theorem poly_window_cost {start req out D c : ℕ}
    (hreq : req ≤ start^D) (hout : start ≤ out) :
    req^c ≤ out^(D*c) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left
    (hreq.trans (Nat.pow_le_pow_left hout D)) c

theorem padding_cost (a n c : ℕ) :
    (a+n+1)^c ≤ (a+1)^c*(n+1)^c := by
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  nlinarith

def LinearPaid (f : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ i : ℕ, f i ≤ C*(i+1)

theorem linear_add {f g : ℕ → ℕ} (hf : LinearPaid f) (hg : LinearPaid g) :
    LinearPaid (fun i => f i + g i) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b, fun i => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add (ha i) (hb i)

theorem linear_seed : LinearPaid (fun i => i+1) := by
  exact ⟨1, by simp⟩

theorem not_linear_square : ¬ LinearPaid (fun i => (i+1)^2) := by
  rintro ⟨C,h⟩
  have hc := h C
  nlinarith

section
variable {W Cert Proof : Type} (T : W → Prop)
variable (V : W → Cert → Prop) (EF : W → Proof → Prop)

theorem total_conversion_sound (hs : ∀ w p, EF w p → T w)
    (f : W → Cert → Proof)
    (hf : ∀ w q, V w q → EF w (f w q)) :
    ∀ w q, V w q → T w := by
  intro w q h
  exact hs w _ (hf w q h)

theorem complete_sound_via_conversion (hc : ∀ w, T w → ∃ q, V w q)
    (hs : ∀ w p, EF w p → T w)
    (f : W → Cert → Proof) (hf : ∀ w q, V w q → EF w (f w q)) :
    ∀ w, T w ↔ ∃ q, V w q := by
  intro w
  exact ⟨hc w, fun ⟨q,h⟩ => total_conversion_sound T V EF hs f hf w q h⟩

theorem padding_transfer (pad : W → W)
    (hT : ∀ w, T (pad w) ↔ T w)
    (hV : ∀ w, T (pad w) ↔ ∃ q, V (pad w) q) :
    ∀ w, T w ↔ ∃ q, V (pad w) q :=
  fun w => (hT w).symm.trans (hV w)
end

/-- Under padding preserving every accepted (even false) proof,
    eventual absence of forged output on this explicit orbit implies
    information-theoretic soundness at the original input. -/
theorem false_padding_obstruction
    {W Cert : Type}
    (T : W → Prop) (V : W → Cert → Prop)
    (pad : ℕ → W → W) (lift : ℕ → W → Cert → Cert)
    (truth : ∀ n w, T (pad n w) ↔ T w)
    (accept : ∀ n w q, V w q → V (pad n w) (lift n w q))
    (secure : ∀ w q, ∃ n, V (pad n w) (lift n w q) → T (pad n w)) :
    ∀ w q, V w q → T w := by
  intro w q h
  obtain ⟨n,hn⟩ := secure w q
  exact (truth n w).mp (hn (accept n w q h))

#print axioms core_downward
#print axioms anchor_paid
#print axioms core_add
#print axioms core_mul
#print axioms linear_window_cost
#print axioms poly_window_cost
#print axioms padding_cost
#print axioms linear_add
#print axioms linear_seed
#print axioms not_linear_square
#print axioms total_conversion_sound
#print axioms complete_sound_via_conversion
#print axioms padding_transfer
#print axioms false_padding_obstruction

end Z2731
