import Mathlib.Tactic.Ring
namespace ATG.Identity3227
variable {R:Type} [CommRing R]

/-- Actual opposite-unit falsifier pair has sum 1. -/
theorem embed_identity (x d:R) :
    ((1-x)+x)*(1+d)-1=d := by ring

/-- With both placeholders zero the embedded IPS first identity
holds for every input, independently of the PIT circuit. -/
theorem embed_first (d:R) : ((0:R)+0)*(1+d)=0 := by ring

/-- Reverse pair-to-one PIT combination, as a fresh indeterminate is
specialized to 0 then 1. Applies to the polynomial coefficient ring. -/
theorem combine_exact (d0 d1:R) : (∀ t:R,d0+t*d1=0) ↔ d0=0∧d1=0 := by
  constructor
  · intro h
    have h0:=h 0
    have h1:=h 1
    simp only [zero_mul,add_zero] at h0
    rw [h0] at h1
    simp only [one_mul,zero_add] at h1
    exact ⟨h0,h1⟩
  · rintro ⟨h0,h1⟩ t
    rw [h0,h1,mul_zero,add_zero]

#print axioms embed_identity
#print axioms embed_first
#print axioms combine_exact
end ATG.Identity3227
