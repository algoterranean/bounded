import GuardedSourceSlack

namespace ATG.GuardedRationalScales
open ATGPaperIIITrace

/-- The spare integer exponent absorbs even a fixed native physical clock
    multiplier and additive start cost, for every polynomial host. -/
theorem eventual_source_guard_affine_cap {a d A₀ A L D C : Nat}
    (hd : 0<d) (had : a≤d) (hscale : A₀*d=L*a) (hslack : A₀<A) :
    ∀ t≥2*D+C+2,∀ r x,x≤(2^(t^L)+2)^D →
      Guard a d r x → C*r+1≤2^(t^A) := by
  intro t ht r x hx hg
  have ht1 : 1≤t := by omega
  have h := guarded_fan_le hd had hscale (C:=2*D+1) (by omega) ht1
    (polynomial_host_bitlength ht1 hx) hg
  let v := (2*D+1)*t^A₀
  have hv : 1≤v := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hC : C+1≤2^(C+1) := (Nat.lt_pow_self (by decide : 1<2)).le
  have hpow : v+C+1≤t^A := by
    have hta : 1≤t^A₀ := Nat.pow_pos (by omega)
    have hmul := Nat.mul_le_mul_right (t^A₀) ht
    have hgap : C+1≤(C+1)*t^A₀ := by
      simpa using Nat.mul_le_mul_left (C+1) hta
    have hvC : v+C+1≤t*t^A₀ := by
      dsimp [v]
      calc
        _ ≤ (2*D+1)*t^A₀+(C+1)*t^A₀ := by omega
        _ = (2*D+C+2)*t^A₀ := by ring
        _ ≤ _ := hmul
    exact hvC.trans (by rw [Nat.mul_comm,←pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega))
  calc
    _≤ C*2^v+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ h) 1
    _≤(C+1)*2^v := by
      rw [Nat.add_mul,one_mul]
      have hvp : 1≤(2:Nat)^v := Nat.pow_pos (by decide)
      omega
    _≤2^(C+1)*2^v := Nat.mul_le_mul_right _ hC
    _=2^(v+C+1) := by rw [←pow_add]; congr 1; omega
    _≤_ := Nat.pow_le_pow_right (by decide) hpow

#print axioms eventual_source_guard_affine_cap
end ATG.GuardedRationalScales
