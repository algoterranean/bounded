import Std
namespace ATG.SmallBias2590

def chi (b : Bool) : Int := if b then -1 else 1
def character (bits : List Bool) : Int := chi (bits.foldr xor false)
def allZero (bits : List Bool) : Bool := bits.all (! ·)

-- Character sum over every subset of k affine equations, expressed
-- recursively on their actual Boolean residuals.
def characterSum : List Bool → Int
  | [] => 1
  | b::bs => characterSum bs + chi b * characterSum bs

theorem affine_sum_exact (bits : List Bool) :
    characterSum bits = if allZero bits then (2:Int)^bits.length else 0 := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · change characterSum bs + chi false * characterSum bs =
        if allZero bs then (2:Int)^(bs.length+1) else 0
      rw [ih]
      split <;> simp [chi,Int.pow_succ] <;> omega
    · change characterSum bs + chi true * characterSum bs = 0
      simp [chi]; omega

theorem character_xor (a b : Bool) : chi (a^^b) = chi a * chi b := by
  cases a <;> cases b <;> decide

-- Exact coefficient error bound for one sign (scale already paid).
theorem signed_error (e b : Int) (hb : b=1 ∨ b=(-1)) (K : Int)
    (h : -K ≤ e ∧ e ≤ K) : -K ≤ b*e ∧ b*e ≤ K := by
  rcases hb with rfl | rfl <;> simp <;> omega

-- The nonzero-character biases are integers after multiplying by a
-- common denominator. Summing at most r signed biases costs r*K.
theorem accumulated_error (es : List Int) (K : Int) (_hK : 0≤K)
    (h : ∀ e∈es, -K ≤ e ∧ e≤K) :
    -((es.length:Int)*K) ≤ es.sum ∧ es.sum≤(es.length:Int)*K := by
  induction es with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ e∈xs, -K ≤ e ∧ e≤K := fun e he=>h e (by simp [he])
    obtain ⟨hl,hu⟩ := ih ht
    simp [Int.add_mul]
    omega

-- If uniform mass of a verified event has a Fourier certificate
-- with bounded aggregate error and the total error is smaller than
-- uniform signal, its generator-side sum is strictly positive.
theorem signal_survives (signal error bound : Int)
    (low : -bound≤error) (gain : bound<signal) : 0 < signal + error := by omega

theorem positive_sum_has_member (xs : List Int)
    (h : 0<xs.sum) : ∃ x∈xs, 0<x := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : 0<x
    · exact ⟨x,by simp,hx⟩
    · have ht : 0<xs.sum := by simp at h; omega
      obtain ⟨y,hy,hp⟩ := ih ht
      exact ⟨y,by simp [hy],hp⟩

theorem minorant_hit (xs : List Int) (hpos : 0<xs.sum)
    (H : Int → Prop) (minor : ∀ x∈xs, 0<x → H x) :
    ∃ x∈xs, H x := by
  obtain ⟨x,hx,hp⟩ := positive_sum_has_member xs hpos
  exact ⟨x,hx,minor x hx hp⟩

#print axioms affine_sum_exact
#print axioms character_xor
#print axioms signed_error
#print axioms accumulated_error
#print axioms signal_survives
#print axioms positive_sum_has_member
#print axioms minorant_hit
end ATG.SmallBias2590
