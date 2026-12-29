import Std
namespace ATG.G2300

-- Exact degree-dk= k extraction for quadratics: any off-degree term
-- has equal nonzero numbers of degree-zero and degree-two factors.
theorem count_balance (a b c k : Nat)
    (hL : a+b+c=k) (hD : b+2*c=k) : a=c := by omega

theorem off_degree_gap (a b c k : Nat)
    (hL : a+b+c=k) (hD : b+2*c=k) (hOff : a+c>0) :
    k+1≤3*a+b := by omega

-- Integer divisibility accounting isolated from polynomial/tensor libraries.
theorem power_product (a b x y : Nat) :
    (2^a*x)*(2^b*y)=2^(a+b)*(x*y) := by
  rw [Nat.pow_add]
  ac_rfl

theorem extra_power_zero (u x k : Nat) (h : k+1≤u) :
    (2^u*x)%(2^(k+1))=0 := by
  have hU : u=k+1+(u-(k+1)) := by omega
  rw [hU,Nat.pow_add,Nat.mul_assoc]
  rw [Nat.mul_comm _ (2^(u-(k+1))*x), Nat.mul_mod_left]

-- A coherent mod-8 perturbation of the middle coefficient retains its
-- half identity and the p-adic low-coefficient gap is unchanged.
theorem central_parity (x d : Nat) :
    ((2+2*d+8*x)/2)%2=(1+d)%2 := by omega

theorem low_exact (x : Nat) : (8+8*x)%(2^3)=0 := by omega

theorem scaled_product_residue (k x y : Nat)
    (h : x%2=y%2) : (2^k*x)%(2^(k+1))=(2^k*y)%(2^(k+1)) := by
  rw [Nat.pow_succ, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h]

-- Slope accounting in numerator units, rational slope λ=u/v (v>0).
-- The total degree and witness/slope terms cancel, leaving strict integral gap.
theorem weighted_gap (r k d weight totalVal off : Int)
    (hr : r>0) (hoff : off>0)
    (h : r*totalVal + weight ≥ r*k*d+off)
    (hzero : weight=0) : totalVal>k*d := by
  subst weight
  by_cases hx : totalVal>k*d
  · exact hx
  · have hh : totalVal≤k*d := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hh (by omega : r≥0)
    rw [←Int.mul_assoc] at hm
    omega

-- Truncated Smith profile counts: r1 unit pivots, r2 total pivots
-- of valuation below two. Integer weighting at x=1/2 is equivalent
-- to counting surviving tuple weights at multiplier 2^k.
theorem profile_weights (n r1 r2 : Nat) (h1 : r1≤r2) (h2 : r2≤n) :
    4*r1+2*(r2-r1)+(n-r2)=n+2*r1+r2 := by omega

theorem low_tuple_weight (k a : Nat) (h : a≤k) :
    2^k≤2^(2*k-a) := by
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem exact_half_profile_bound (n r1 r2 : Nat)
    (h1 : r1≤r2) (h2 : r2≤n) (gap : 2*r1+r2<n) :
    4*r1+2*(r2-r1)+(n-r2)<2*n := by
  rw [profile_weights n r1 r2 h1 h2]
  omega

#print axioms count_balance
#print axioms off_degree_gap
#print axioms power_product
#print axioms extra_power_zero
#print axioms central_parity
#print axioms low_exact
#print axioms scaled_product_residue
#print axioms weighted_gap
#print axioms profile_weights
#print axioms low_tuple_weight
#print axioms exact_half_profile_bound
end ATG.G2300
