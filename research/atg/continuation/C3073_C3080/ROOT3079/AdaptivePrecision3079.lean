import PaperII
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace Root3079
open ATG.PaperII

/-- Charged common content plus strict excess precision forces the coordinate
    to vanish, even when its descriptor depends arbitrarily on history. -/
theorem excess_precision {p X t q e c b : Nat}
    (hp : p.Prime) (hd : p^q ∣ X^t + e) (he : p^q ∣ e)
    (hbig : t*(c+b) < q) (hv : X ≠ 0 → X.factorization p ≤ c+b) : X = 0 := by
  by_contra hne
  have hpow : p^q ∣ X^t := (Nat.dvd_add_iff_left he).mpr hd
  have hx := (hp.pow_dvd_iff_le_factorization (pow_ne_zero t hne)).mp hpow
  rw [Nat.factorization_pow] at hx
  simp only [Finsupp.smul_apply, smul_eq_mul] at hx
  exact (Nat.not_le_of_lt hbig) (hx.trans (Nat.mul_le_mul_left t (hv hne)))

/-- Exact finite integer version of the Bernoulli block amplification. -/
theorem block_growth {A B n M s : Nat} (hB : 0 < B) (hBn : B ≤ n)
    (hAB : B < A) (hs : M*n ≤ s) :
    2^M * B^s ≤ A^s := by
  have hn : 1 ≤ n := hB.trans_le hBn
  have hbern : B^n + n*B^(n-1) ≤ (B+1)^n := by
    simpa using (pow_add_mul_le_add_pow (a:=B) (b:=1) (Nat.zero_le _) (Nat.zero_le _) n)
  have hsplit : B^n = B * B^(n-1) := by
    conv_lhs => rw [←Nat.sub_add_cancel hn, pow_succ']
  have hb : B^n ≤ n*B^(n-1) := by
    rw [hsplit]; exact Nat.mul_le_mul_right _ hBn
  have ht : 2*B^n ≤ A^n := by
    rw [Nat.two_mul]
    exact (Nat.add_le_add_left hb _).trans (hbern.trans (Nat.pow_le_pow_left (by omega) n))
  have hm := Nat.pow_le_pow_left ht M
  rw [mul_pow, ←pow_mul, ←pow_mul] at hm
  have rem : B^(s-M*n) ≤ A^(s-M*n) := Nat.pow_le_pow_left (by omega) _
  have he : n*M+(s-M*n)=s := by rw [Nat.mul_comm n M, Nat.add_sub_of_le hs]
  calc
    2^M*B^s = (2^M*B^(n*M))*B^(s-M*n) := by rw [mul_assoc, ←pow_add, he]
    _ ≤ A^(n*M)*A^(s-M*n) := Nat.mul_le_mul hm rem
    _ = A^s := by rw [←pow_add, he]

/-- A bounded positive coefficient cannot cancel a dominated nonzero power. -/
theorem coefficient_dominance {A B U V M s h : Nat}
    (hB : 0 < B) (hU : 0 < U) (hV : V ≤ M^h)
    (hpow : 2^M * B^s ≤ A^s) (hlarge : M^h < 2^M) :
    V * B^s < U * A^s := by
  have hv' := Nat.mul_le_mul_right (B^s) hV
  have h2 := Nat.mul_lt_mul_of_pos_right hlarge (pow_pos hB s)
  have hu := Nat.mul_le_mul_right (A^s) (show 1 ≤ U from hU)
  simp only [one_mul] at hu
  exact hv'.trans_lt (h2.trans_le (hpow.trans hu))

/-- Divisibility gives a far better noncancellation test than real growth:
    if unequal positive bases cancel with small positive coefficients, one
    coefficient is at least 2^s. -/
theorem cancellation_height {A B U V s : Nat} (hA : 0<A) (hB : 0<B)
    (hU : 0<U) (hV : 0<V) (hAB : A≠B) (heq : U*A^s=V*B^s) :
    2^s ≤ max U V := by
  obtain ⟨g,a,b,hg,hcp,ha,hb⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left B hA)
  have hapos : 0<a := Nat.pos_of_ne_zero (by intro ha0; simp [ha0] at ha; omega)
  have hbpos : 0<b := Nat.pos_of_ne_zero (by intro hb0; simp [hb0] at hb; omega)
  have hab : a≠b := by intro hh; apply hAB; rw [ha,hb,hh]
  rw [ha,hb,mul_pow,mul_pow,←mul_assoc,←mul_assoc] at heq
  have heq' := Nat.eq_of_mul_eq_mul_right (pow_pos hg s) heq
  have da : a^s ∣ V*b^s := ⟨U, by rw [←heq', Nat.mul_comm U]⟩
  have db : b^s ∣ U*a^s := ⟨V, by rw [heq', Nat.mul_comm V]⟩
  have dV := (hcp.pow s s).dvd_of_dvd_mul_right da
  have dU := (hcp.pow s s).symm.dvd_of_dvd_mul_right db
  by_cases haf : 2≤a
  · exact (Nat.pow_le_pow_left haf s).trans ((Nat.le_of_dvd hV dV).trans (le_max_right _ _))
  · have hbf : 2≤b := by omega
    exact (Nat.pow_le_pow_left hbf s).trans ((Nat.le_of_dvd hU dU).trans (le_max_left _ _))

/-- Actual old count-modulus from arbitrary adaptive descriptor inequalities.
    The hypotheses are only required on genuine successful raw checks. -/
theorem adaptive_count_modulus {W:Type} (V:W→W→Bool) (h:Nat→Nat→W)
    (g:Nat→W) (S:Nat→Prop) (B:Nat→Nat)
    (p X t q e c b:Nat→Nat→Nat)
    (hp:∀ j m, (p j m).Prime)
    (hd:∀ j m, S m→V (g m) (h j m)=true→(p j m)^(q j m)∣(X j m)^(t j m)+e j m)
    (he:∀ j m, S m→V (g m) (h j m)=true→(p j m)^(q j m)∣e j m)
    (hbig:∀ j m, B j<m→(t j m)*(c j m+b j m)<q j m)
    (hv:∀ j m, S m→V (g m) (h j m)=true→X j m≠0→
      (X j m).factorization (p j m)≤c j m+b j m)
    (hn:∀ j m, B j<m→S m→V (g m) (h j m)=true→X j m≠0):
    CountModulus V h g S (fun j=>some (B j+1)):=by
  intro j _
  let K:=Finset.range (B j+1)
  refine ⟨B j+1,rfl,K.toList,Finset.nodup_toList _,?_,?_⟩
  · rw [Finset.length_toList]; simp [K]
  · intro m hm hs
    rw [Finset.mem_toList]
    change m∈Finset.range (B j+1)
    apply Finset.mem_range.mpr
    by_contra hB
    have hgt:B j<m:=by omega
    exact hn j m hgt hm hs (excess_precision (hp j m) (hd j m hm hs)
       (he j m hm hs) (hbig j m hgt) (hv j m hm hs))

#print axioms excess_precision
#print axioms block_growth
#print axioms coefficient_dominance
#print axioms cancellation_height
#print axioms adaptive_count_modulus
end Root3079
