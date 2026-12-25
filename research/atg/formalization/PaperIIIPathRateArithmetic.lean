import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace ATGPaperIIIInterpreterPrimePathCardinality

/-- Exact positive rational numerator representation, with no truncation
    because the numerator is nonnegative. -/
theorem ratRate_eq (x:ℚ) (hx:0≤x) : (x.num.toNat:ℚ)/(x.den:ℚ)=x := by
  have hN:(x.num.toNat:ℤ)=x.num:=Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
  have hC:(x.num.toNat:ℚ)=(x.num:ℚ):=by exact_mod_cast hN
  rw [hC,Rat.num_div_den]

theorem rat_num_pos (x:ℚ) (hx:0<x) : 0<x.num.toNat := by
  have h:=Rat.num_pos.mpr hx
  omega

theorem rat_num_lt_den (x:ℚ) (hx:0≤x) (h1:x<1) : x.num.toNat<x.den := by
  have hd:(0:ℚ)<x.den:=by exact_mod_cast x.den_pos
  have h: (x.num.toNat:ℚ)/(x.den:ℚ)<1:=by rw [ratRate_eq x hx]; exact h1
  have ht: (x.num.toNat:ℚ)<x.den:=by simpa using (div_lt_iff₀ hd).mp h
  exact_mod_cast ht

theorem rat_cross_lt (x y:ℚ) (hx:0≤x) (hy:0≤y) (hxy:x<y) :
    x.num.toNat*y.den<y.num.toNat*x.den := by
  have hd:(0:ℚ)<x.den:=by exact_mod_cast x.den_pos
  have he:(0:ℚ)<y.den:=by exact_mod_cast y.den_pos
  have h:(x.num.toNat:ℚ)/(x.den:ℚ)<(y.num.toNat:ℚ)/(y.den:ℚ):=by
    rw [ratRate_eq x hx,ratRate_eq y hy]; exact hxy
  have hh: (x.num.toNat:ℚ)*y.den<(y.num.toNat:ℚ)*x.den:=(div_lt_div_iff₀ hd he).mp h
  exact_mod_cast hh

end ATGPaperIIIInterpreterPrimePathCardinality

#print axioms ATGPaperIIIInterpreterPrimePathCardinality.ratRate_eq
#print axioms ATGPaperIIIInterpreterPrimePathCardinality.rat_num_pos
#print axioms ATGPaperIIIInterpreterPrimePathCardinality.rat_num_lt_den
#print axioms ATGPaperIIIInterpreterPrimePathCardinality.rat_cross_lt