import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace ATG.G2764.Density
open scoped BigOperators

-- Average over all nonzero parity constraints v. For each full-rank hash
-- seed, ≥2^m−1 such v belong to row span; for deficient seeds all v give
-- output discrepancy. Hence one *fixed* v forces average discrepancy.
theorem averaging {V S:Type}[Fintype V][Fintype S][Nonempty V]
    (bad:V→S→Bool)(B:Nat)(h:∀ s:S,B≤∑ v:V,(bad v s).toNat):
    ∃ v:V,Fintype.card S*B≤Fintype.card V*(∑ s:S,(bad v s).toNat):=by
  classical
  obtain ⟨v,hv,hmax⟩:=Finset.exists_max_image Finset.univ (fun v:V=>∑ s:S,(bad v s).toNat) Finset.univ_nonempty
  refine ⟨v,?_⟩
  have hlo:(∑ s:S,B)≤∑ s:S,∑ v:V,(bad v s).toNat:=Finset.sum_le_sum (fun s _=>h s)
  have hup:(∑ v':V,∑ s:S,(bad v' s).toNat)≤∑ v':V,∑ s:S,(bad v s).toNat:=Finset.sum_le_sum (fun v' h' => hmax v' h')
  rw [Finset.sum_comm] at hlo
  have hh:=hlo.trans hup
  simpa only [Finset.sum_const,nsmul_eq_mul] using hh

-- R near d/m. Upper-density exponent for compilable seeds is R*(m-B).
-- Needed error has extra q*m loss, while any high-minentropy strong linear
-- extractor has lower-error exponent d-m+2. For B small relative to m,
-- these exponents are incompatible, regardless of allowing very small δ.
theorem incompatible (d m B lam R q:Nat)(hm:0<m)(hd:lam≤d)(hdm:m≤d)(hB:B≤m)
    (hR:R=(d-lam)/m)(hsmall:lam+R*B+2<q*m):
    d-m+2<R*(m-B)+q*m:=by
  have h0:=Nat.mod_add_div (d-lam) m
  have h1:=Nat.mod_lt (d-lam) hm
  rw [←hR] at h0
  rw [Nat.mul_comm m R] at h0
  have h2:R*(m-B)+R*B=R*m:=by rw [←Nat.mul_add,Nat.sub_add_cancel hB]
  omega

#print axioms averaging
#print axioms incompatible
end ATG.G2764.Density
