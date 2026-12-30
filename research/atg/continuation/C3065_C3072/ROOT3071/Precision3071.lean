import PaperII
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace Root3071
open ATG.PaperII

/-- Full arithmetic correction does not erase the charged base-place precision. -/
theorem power_precision_forces_zero {p x t q e b : Nat}
    (hp : p.Prime) (hd : p^q ∣ x^t + e) (he : p^q ∣ e)
    (hbig : t*b < q) (hb : x ≠ 0 → x.factorization p ≤ b) : x = 0 := by
  by_contra hx
  have hpow : p^q ∣ x^t := (Nat.dvd_add_iff_left he).mpr hd
  have hnon : x^t ≠ 0 := pow_ne_zero t hx
  have hval := (hp.pow_dvd_iff_le_factorization hnon).mp hpow
  rw [Nat.factorization_pow] at hval
  simp only [Finsupp.smul_apply, smul_eq_mul] at hval
  exact (Nat.not_le_of_lt hbig) (hval.trans (Nat.mul_le_mul_left t (hb hx)))

/-- For a fixed precision certificate, actual successes beyond B lie in exactly
    one possible exceptional zero (r). This is the archived PCM interface. -/
theorem precision_count_modulus {W : Type} (V : W → W → Bool)
    (h : Nat → Nat → W) (g : Nat → W) (S : Nat → Prop)
    (B r : Nat → Nat) (p x t q e b : Nat → Nat → Nat)
    (hp : ∀ j m, (p j m).Prime)
    (hd : ∀ j m, S m → V (g m) (h j m) = true →
      (p j m)^(q j m) ∣ (x j m)^(t j m) + e j m)
    (he : ∀ j m, S m → V (g m) (h j m) = true →
      (p j m)^(q j m) ∣ e j m)
    (hbig : ∀ j m, B j < m → (t j m)*(b j m) < q j m)
    (hb : ∀ j m, x j m ≠ 0 → (x j m).factorization (p j m) ≤ b j m)
    (hr : ∀ j m, x j m = 0 → m = r j) :
    CountModulus V h g S (fun j => some (B j + 2)) := by
  intro j _
  let K := insert (r j) (Finset.range (B j+1))
  refine ⟨B j + 2, rfl, K.toList, Finset.nodup_toList _, ?_, ?_⟩
  · rw [Finset.length_toList]
    exact (Finset.card_insert_le _ _).trans (by simp)
  · intro m hm hv
    rw [Finset.mem_toList]
    change m ∈ insert (r j) (Finset.range (B j+1))
    by_cases hB : m ≤ B j
    · exact Finset.mem_insert_of_mem (Finset.mem_range.mpr (by omega))
    · have hz := power_precision_forces_zero (hp j m) (hd j m hm hv)
        (he j m hm hv) (hbig j m (by omega)) (hb j m)
      rw [hr j m hz]
      exact Finset.mem_insert_self _ _

#print axioms power_precision_forces_zero
#print axioms precision_count_modulus
end Root3071
