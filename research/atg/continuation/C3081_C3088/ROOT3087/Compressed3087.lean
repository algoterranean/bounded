import PaperII
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace Root3087
open ATG.PaperII

/-- Unequal prime-exponent vectors cannot be cancelled by a coefficient
    whose actual prime valuation is below the corresponding exponent gap. -/
theorem prime_gap_nonzero {p A B U V H : Nat}
    (hA:A≠0) (hB:B≠0) (hU:U≠0) (hV:V≠0)
    (hv:V.factorization p≤H) (hg:B.factorization p+H<A.factorization p) :
    U*A≠V*B := by
  intro he
  have hh := congrArg (fun t : Nat => t.factorization p) he
  change (U*A).factorization p = (V*B).factorization p at hh
  rw [Nat.factorization_mul hU hA,Nat.factorization_mul hV hB] at hh
  simp only [Finsupp.add_apply] at hh
  omega

/-- Physical local content can be removed before representing the coordinate.
    This identity holds even for huge powers, not only paid expanded words. -/
theorem content_factorization {p c Y : Nat} (hp:p.Prime) (hy:Y≠0) :
    (p^c*Y).factorization p = c+Y.factorization p := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hy]
  rw [Finsupp.add_apply, Nat.factorization_pow_self hp]

/-- A residue of a normalized coordinate with too much retained precision
    cannot meet the actual error-constrained divisibility test. -/
theorem compressed_precision {p Y t q e b : Nat}
    (hp:p.Prime) (hd:p^q∣Y^t+e) (he:p^q∣e)
    (hbig:t*b<q) (hv:Y≠0→Y.factorization p≤b) : Y=0 := by
  by_contra hy
  have hpow : p^q∣Y^t := (Nat.dvd_add_iff_left he).mpr hd
  have hx := (hp.pow_dvd_iff_le_factorization (pow_ne_zero t hy)).mp hpow
  rw [Nat.factorization_pow] at hx
  simp only [Finsupp.smul_apply,smul_eq_mul] at hx
  exact (Nat.not_le_of_lt hbig) (hx.trans (Nat.mul_le_mul_left t (hv hy)))

/-- The old actual Val count resource follows from a certified normalized
    local residue without paying the entire (potentially enormous) integer. -/
theorem compressed_count {W:Type} (V:W→W→Bool) (h:Nat→Nat→W)
    (g:Nat→W) (S:Nat→Prop) (B:Nat→Nat) (p Y t q e b:Nat→Nat→Nat)
    (hp:∀ j m, (p j m).Prime)
    (hd:∀ j m,S m→V (g m) (h j m)=true→(p j m)^(q j m)∣(Y j m)^(t j m)+e j m)
    (he:∀ j m,S m→V (g m) (h j m)=true→(p j m)^(q j m)∣e j m)
    (hbig:∀ j m,B j<m→(t j m)*(b j m)<q j m)
    (hv:∀ j m,S m→V (g m) (h j m)=true→Y j m≠0→(Y j m).factorization (p j m)≤b j m)
    (hn:∀ j m,B j<m→S m→V (g m) (h j m)=true→Y j m≠0) :
    CountModulus V h g S (fun j=>some (B j+1)) := by
  intro j _
  let K := Finset.range (B j+1)
  refine ⟨B j+1,rfl,K.toList,Finset.nodup_toList _,?_,?_⟩
  · rw [Finset.length_toList]; simp [K]
  · intro m hm hs
    rw [Finset.mem_toList]
    change m∈Finset.range (B j+1)
    apply Finset.mem_range.mpr
    by_contra hb
    have hgt:B j<m:=by omega
    exact hn j m hgt hm hs (compressed_precision (hp j m) (hd j m hm hs)
      (he j m hm hs) (hbig j m hgt) (hv j m hm hs))

#print axioms prime_gap_nonzero
#print axioms content_factorization
#print axioms compressed_precision
#print axioms compressed_count
end Root3087
