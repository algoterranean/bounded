import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace ROOT3255

/-- Upper reciprocal Bernoulli estimate; valid even when the last factor
is negative. The proof does not assume multiplicativity of tensor rank. -/
theorem reciprocalBernoulli (x : ℚ) (hx : 0 ≤ x) (r : ℕ) :
    (1+x)^r * (1-(r:ℚ)*x) ≤ 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hp : 0 ≤ (1+x)^r := pow_nonneg (by linarith) _
    have hm : (1+x)*(1-((r+1:ℕ):ℚ)*x) ≤ 1-(r:ℚ)*x := by
      push_cast
      nlinarith [sq_nonneg x, mul_nonneg (Nat.cast_nonneg r : (0:ℚ) ≤ (r:ℚ)) (sq_nonneg x)]
    calc
      (1+x)^(r+1)*(1-((r+1:ℕ):ℚ)*x)
          = (1+x)^r*((1+x)*(1-((r+1:ℕ):ℚ)*x)) := by rw [pow_succ]; ring
      _ ≤ (1+x)^r*(1-(r:ℚ)*x) := mul_le_mul_of_nonneg_left hm hp
      _ ≤ 1 := ih

/-- For sufficient paid padding, the defect factor consumes less than
one more half-slot per retained component. -/
theorem defectEstimate (x δ : ℚ) (hx:0≤x) (hd:0≤δ) (r:ℕ)
    (hsmall:(r:ℚ)*x*(2*δ+2)≤1) :
    δ*(1+x)^r ≤ δ+1/2 := by
  let p := (1+x)^r
  have hp : 0≤p := pow_nonneg (by linarith) _
  have hb : p*(1-(r:ℚ)*x)≤1 := reciprocalBernoulli x hx r
  have hpos : 0 < 2*δ+2 := by linarith
  have hsmall' : (r:ℚ)*x ≤ 1/(2*δ+2) := (le_div_iff₀ hpos).2 hsmall
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hsmall' 1) hp
  have h1 : p*(1-1/(2*δ+2)) ≤ 1 := hmul.trans hb
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
  have h3 : p*(2*δ+1) ≤ 2*δ+2 := by
    calc
      p*(2*δ+1) = (p*(1-1/(2*δ+2)))*(2*δ+2) := by field_simp; ring
      _ ≤ 2*δ+2 := by simpa using h2
  have hδ := mul_le_mul_of_nonneg_right h3 hd
  have hprod : 0 ≤ (2*δ+1) := by linarith
  have hc : (δ+1/2)*(2*δ+1) ≥ δ*(2*δ+2) := by nlinarith
  have hx' : (δ*p)*(2*δ+1)≤(δ+1/2)*(2*δ+1) := by
    calc
      (δ*p)*(2*δ+1) = (p*(2*δ+1))*δ := by ring
      _ ≤ δ*(2*δ+2) := by simpa [mul_comm] using hδ
      _ ≤ _ := hc
  change δ*p ≤ δ+1/2
  by_contra h
  have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge h) (by linarith : 0 < 2*δ+1)
  exact (not_lt_of_ge hx') hlt

/-- Polynomial derivative bound for comparing powers with padded base. -/
theorem powIncrease (n d : ℚ) (hn:0≤n) (hd:0≤d) (j:ℕ) :
    (n+d)^(j+1) ≤ n^(j+1) + ((j:ℚ)+1)*d*(n+d)^j := by
  have hnd : n ≤ n+d := by linarith
  have hnn : 0 ≤ n+d := by linarith
  have hle : n^(j+1) ≤ (n+d)^(j+1) := pow_le_pow_left₀ hn hnd _
  have h := abs_pow_sub_pow_le (a := n+d) (b := n) (n := j+1)
  rw [abs_of_nonneg (sub_nonneg.mpr hle), show n+d-n=d by ring,
      abs_of_nonneg hd, abs_of_nonneg hnn, abs_of_nonneg hn, max_eq_left hnd] at h
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
  calc
    (n+d)^(j+1) ≤ d*((j:ℚ)+1)*(n+d)^j+n^(j+1) := sub_le_iff_le_add.mp h
    _ = n^(j+1)+((j:ℚ)+1)*d*(n+d)^j := by ring

/-- Exact budget after independent marginal removal and derivative basis. -/
theorem residualBudget (nPow kPow M a q m δ : ℕ)
    (hshape:a=3*m) (hdef:q+2*m=a+δ)
    (hpay:M*a≤nPow) (hgap:kPow<nPow+M*(δ+1))
    (r:ℕ) (hr:r≤kPow) (hrem:nPow-M*a≤r) :
    r-(nPow-M*a) < M*(q+2*m+1) := by
  have hid : M*(q+2*m+1)=M*a+M*(δ+1) := by
    rw [show q+2*m+1=a+(δ+1) by omega,Nat.mul_add]
  omega

/-- If the sum of block residual ranks is below one extra per block,
some block realizes the base pivot rank. -/
theorem oneGoodBlock {M m : ℕ} (r : Fin M → ℕ)
    (hl : ∀ i, 2*m≤r i) (hs:∑ i, r i < M*(2*m+1)) :
    ∃ i, r i=2*m := by
  by_contra h
  push_neg at h
  have hh : ∀ i, 2*m+1≤r i := fun i => by have := hl i; have := h i; omega
  have hsum := Finset.sum_le_sum (fun i (_:i ∈ Finset.univ) => hh i)
  have hsum' : M*(2*m+1) ≤ ∑ i, r i := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  exact (not_le_of_gt hs) hsum'

#print axioms reciprocalBernoulli
#print axioms defectEstimate
#print axioms powIncrease
#print axioms residualBudget
#print axioms oneGoodBlock
end ROOT3255
