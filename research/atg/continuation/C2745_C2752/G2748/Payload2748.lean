import Packing2634
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
namespace ATG.G2748.Payload

-- At gate row i≥G/4, parent fields of q=log₂(G)-2 bits are legal
-- (and even less than i); first rows and final three are separate.
theorem payload_legal (N i q p:Nat)(hi:2^q≤i)(hp:p<2^q):p<N+i:=by omega

theorem payload_bound (q w p:Nat)(h:q≤w)(hp:p<2^q):p<2^w:=
  lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide) h)

-- Exact historical parent field readout for the payload row, including
-- both different raw parent indices. Not circuit-function quotient.
theorem actual_payload_read (w:Nat)(rs:D2634.Rows)(H:∀ a∈D2634.flattenRows rs,a<2^w)(i:Nat)(hi:i<rs.length):
    let c:=D2634.packed w rs
    D2634.wireIndex w c (2*i)=rs[i].1 ∧ D2634.wireIndex w c (2*i+1)=rs[i].2 := by
  exact (D2634.packed_fields w rs H).2 i hi

-- u=log₂ G, t=G/4. Payload L=2(3t−3)(u−2).
-- A reachable rooted NAND graph with G gates has ≤G+1 reference leaves,
-- each ≤2G possibilities, and ≤2G+1 parser tags. Counting all h≤G
-- adds at most u+1 bits. Thus B below bounds log₂ of effective image.
theorem exponent_gap (u t:Nat)(hu:32≤u)(ht:u≤t):
    (4*t+1)*(u+1)+2*(4*t)+1+(u+1)+4*t ≤ 2*(3*t-3)*(u-2) := by
  have h1:3*t-3+3=3*t:=by omega
  have h2:u-2+2=u:=by omega
  have ht32:32≤t:=by omega
  -- work over integers to normalize the two nonnegative subtraction terms
  zify at h1 h2 hu ht ht32 ⊢
  push_cast [show 3≤3*t by omega,show 2≤u by omega] at *
  nlinarith [mul_le_mul_of_nonneg_right (show (32:ℤ)≤u by omega) (show 0≤(t:ℤ) by omega),
    show (u:ℤ)≤t by omega]

#print axioms payload_legal
#print axioms payload_bound
#print axioms actual_payload_read
#print axioms exponent_gap
end ATG.G2748.Payload
