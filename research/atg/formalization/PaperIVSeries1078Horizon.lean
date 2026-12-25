import PaperIVSeries1077Cycle
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! E945: floor stability is proved for every nonnegative lower rational
approximation in an ordered floor field. The finite horizon is a strict
exact-arithmetic inequality; no floating-point or approximation oracle. -/
namespace ATG.PaperIVSeries1078

open ATG.PaperIVSeries1077

section OrderedFloor
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [FloorRing F]

/-- If x is a lower-rational approximant plus a small positive error,
the integer floor of the t-scaled slope is precisely the genuine
integer quotient. The gap to the *next* integer is at least 1/q,
including a rational floor that is exactly integral. -/
theorem lower_rational_floor_exact (p q t : Nat) (x : F) (hq : 0 < q)
    (hlo : (p:F)/(q:F) ≤ x)
    (herr : (t:F)*(x-(p:F)/(q:F)) < 1/(q:F)) :
    ⌊(t:F)*x⌋₊ = (t*p)/q := by
  have hqF : 0 < (q:F) := by exact_mod_cast hq
  have htF : 0 ≤ (t:F) := by positivity
  have hpF : 0 ≤ (p:F) := by positivity
  have hx : 0 ≤ x := le_trans (div_nonneg hpF hqF.le) hlo
  let D := (t*p)/q
  have hDlower : D*q ≤ t*p := Nat.div_mul_le_self _ _
  have hmod : (t*p)%q < q := Nat.mod_lt _ hq
  have hdecomp : (t*p)%q + D*q = t*p := by
    dsimp [D]
    simpa [mul_comm] using (Nat.mod_add_div (t*p) q)
  have hDupper : t*p+1 ≤ D*q+q := by omega
  have hlowF : (D:F)*(q:F) ≤ (t:F)*(p:F) := by exact_mod_cast hDlower
  have huppF : (t:F)*(p:F)+1 ≤ (D:F)*(q:F)+(q:F) := by exact_mod_cast hDupper
  have hrat : (t:F)*((p:F)/(q:F)) = ((t:F)*(p:F))/(q:F) := by ring
  have hDle : (D:F) ≤ (t:F)*x := by
    have hr : (D:F) ≤ ((t:F)*(p:F))/(q:F) := (le_div_iff₀ hqF).mpr hlowF
    rw [← hrat] at hr
    exact le_trans hr (mul_le_mul_of_nonneg_left hlo htF)
  have hscaled : ((t:F)*(x-(p:F)/(q:F)))*(q:F) < 1 :=
    (lt_div_iff₀ hqF).mp herr
  have hdecompF : ((t:F)*x)*(q:F) =
      ((t:F)*(x-(p:F)/(q:F)))*(q:F)+(t:F)*(p:F) := by
    field_simp
    ring
  have hDlt : (t:F)*x < (D:F)+1 := by
    apply (lt_of_mul_lt_mul_right ?_ hqF.le)
    rw [hdecompF,add_mul,one_mul]
    linarith
  exact (Nat.floor_eq_iff (mul_nonneg htF hx)).mpr ⟨hDle,hDlt⟩

/-- The actual lower mechanical word in an ordered floor field. -/
noncomputable def mechanicalWord (x : F) (n : Nat) : Nat :=
  ⌊((n+1:Nat):F)*x⌋₊ - ⌊(n:F)*x⌋₊

/-- Simultaneous exact floor comparison at both endpoints of every
index up to a supplied horizon. -/
theorem mechanicalWord_horizon (p q H : Nat) (x : F) (hq : 0 < q)
    (hlo : (p:F)/(q:F) ≤ x)
    (herr : ((H+1:Nat):F)*(x-(p:F)/(q:F)) < 1/(q:F)) :
    ∀ n ≤ H, mechanicalWord x n = ratWord p q n := by
  intro n hn
  have he : 0 ≤ x-(p:F)/(q:F) := sub_nonneg.mpr hlo
  have ht : ∀ t ≤ H+1, (t:F)*(x-(p:F)/(q:F)) < 1/(q:F) := by
    intro t ht
    have hcast : (t:F) ≤ ((H+1:Nat):F) := by exact_mod_cast ht
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcast he) herr
  unfold mechanicalWord ratWord
  rw [lower_rational_floor_exact p q (n+1) x hq hlo (ht _ (by omega)),
      lower_rational_floor_exact p q n x hq hlo (ht _ (by omega))]

/-- E945's concrete rational cutoff. A next approximant denominator Q,
tail strictly smaller than 2/Q, and 4 q (H+1) ≤ Q certify the whole
agreement interval. This integer inequality avoids any real-valued
or symbolic floor in the actual horizon certificate. -/
theorem mechanicalWord_cutoff (p q Q H : Nat) (x : F)
    (hq : 0 < q) (hQ : 0 < Q)
    (hlo : (p:F)/(q:F) ≤ x)
    (htail : x-(p:F)/(q:F) < 2/(Q:F))
    (hcert : 4*q*(H+1) ≤ Q) :
    ∀ n ≤ H, mechanicalWord x n = ratWord p q n := by
  have hqF : 0 < (q:F) := by exact_mod_cast hq
  have hQF : 0 < (Q:F) := by exact_mod_cast hQ
  have hHF : 0 < ((H+1:Nat):F) := by positivity
  have hcertF : 4*(q:F)*((H+1:Nat):F) ≤ (Q:F) := by exact_mod_cast hcert
  apply mechanicalWord_horizon p q H x hq hlo
  have hscale : ((H+1:Nat):F)*(x-(p:F)/(q:F)) <
      ((H+1:Nat):F)*(2/(Q:F)) := mul_lt_mul_of_pos_left htail hHF
  refine lt_trans hscale ?_
  apply (lt_div_iff₀ hqF).mpr
  have hprod : ((H+1:Nat):F)*(2/(Q:F))*(q:F) =
      (2*(q:F)*((H+1:Nat):F))/(Q:F) := by ring
  rw [hprod]
  apply (div_lt_iff₀ hQF).mpr
  have hpos : 0 < (q:F)*((H+1:Nat):F) := mul_pos hqF hHF
  nlinarith

/-- The displayed division cutoff H=floor(Q/(4q))-1 has the required
integer certificate whenever Q is at least 4q. -/
theorem cutoff_integer_certificate (q Q : Nat) (hq : 0 < q)
    (hQ : 4*q ≤ Q) :
    4*q*(Q/(4*q)-1+1) ≤ Q := by
  have hdiv : 0 < Q/(4*q) := Nat.div_pos hQ (by omega)
  have hd := Nat.div_mul_le_self Q (4*q)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Q/(4*q)),mul_comm]
  exact hd

theorem mechanicalWord_exact_cutoff (p q Q : Nat) (x : F)
    (hq : 0 < q) (hQ : 4*q ≤ Q)
    (hlo : (p:F)/(q:F) ≤ x)
    (htail : x-(p:F)/(q:F) < 2/(Q:F)) :
    ∀ n ≤ Q/(4*q)-1, mechanicalWord x n = ratWord p q n := by
  apply mechanicalWord_cutoff p q Q (Q/(4*q)-1) x hq (by omega) hlo htail
  exact cutoff_integer_certificate q Q hq hQ

end OrderedFloor
end ATG.PaperIVSeries1078
