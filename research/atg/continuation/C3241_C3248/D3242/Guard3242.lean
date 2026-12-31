import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.NoncommRing
namespace ATG.Guard3242
theorem scalar_shift {R : Type*} [Ring R] (p e : ℕ)
    [Fact p.Prime] [CharP R p] (H B : R)
    (hc : Commute H B) (hb : B ^ (p^e)=B) :
    (H+B) ^ (p^e) - (H+B)=H^(p^e)-H := by
  rw [add_pow_char_pow_of_commute p e hc,hb]
  noncomm_ring

theorem detector_factor {R : Type*} [Ring R] (H : R) (q : ℕ) (hq : 0<q) :
    H ^ q-H = H*(H^(q-1)-1) := by
  rw [mul_sub,mul_one,← pow_succ']
  congr 2
  omega

theorem occurrence_padding (e a b t : ℕ) (h:b+t≥3*e-a) :
    4*(a+3*t)+(b+t)+1 > 3*(e+t+a+3*t) := by omega

theorem delta_from_core (m d : ℕ) (h:d≥3*m) :
    d+1>3*m ∧ d+2*m-3*m≥2*m := by omega

theorem affine_add_shift (a b c : Int) : a+b=c → a+c-b=2*a := by omega
#print axioms scalar_shift
#print axioms detector_factor
#print axioms occurrence_padding
#print axioms delta_from_core
#print axioms affine_add_shift
end ATG.Guard3242
