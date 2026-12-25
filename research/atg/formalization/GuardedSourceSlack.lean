import GuardedRationalScales
import GuardedFamilyLower

/-! An independent intermediate exponent is needed for the global
program grammar: each fixed numeric term has its own polynomial host
bound, so no single constant factor at the exact source scale is
sufficient. The strict slack absorbs every fixed host degree. -/
namespace ATG.GuardedRationalScales
open ATGPaperIIITrace ATG.GuardedGateCompiler

theorem triple_ratio_scales {a d b e : Nat}
    (ha : 0<a) (hd : 0<d) (he : 0<e) (hab : a*e<b*d) (hb : b<e) :
    let A₀ := 3*a*e
    let A := 2*a*e+b*d
    let B := a*e+2*b*d
    let L := 3*d*e
    1≤A₀ ∧ A₀<A ∧ A<B ∧ B<L ∧ A₀*d=L*a ∧ B*e<L*b := by
  dsimp
  refine ⟨Nat.mul_pos (Nat.mul_pos (by decide) ha) he,by nlinarith,by nlinarith,?_,by ring,?_⟩
  · have hm := Nat.mul_lt_mul_of_pos_right hb hd
    nlinarith
  · have hm := Nat.mul_lt_mul_of_pos_right hab he
    nlinarith

theorem polynomial_host_bitlength {D L t x : Nat} (ht : 1≤t)
    (hx : x≤(2^(t^L)+2)^D) : bitlen x≤(2*D+1)*t^L := by
  have hv : 1≤t^L := Nat.pow_pos (by omega)
  have h2 : 2≤2^(t^L) := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hv
  have hx' : 2^(t^L)+2≤2^(2*t^L) := by
    calc
      _≤2^(t^L)*2 := by omega
      _=2^(t^L+1) := by rw [pow_succ]
      _≤_ := Nat.pow_le_pow_right (by decide) (by omega)
  have hxb : x≤2^(2*D*t^L) := hx.trans (by
    calc
      _≤(2^(2*t^L))^D := Nat.pow_le_pow_left hx' _
      _=_ := by rw [←pow_mul]; congr 1; ring)
  have hxs : x<2^(2*D*t^L+1) := hxb.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  calc
    _≤2*D*t^L+1 := bitlen_le_of_lt_pow hxs
    _≤(2*D+1)*t^L := by rw [add_mul,one_mul]; omega

theorem eventual_source_guard_cap {a d A₀ A L D : Nat}
    (hd : 0<d) (had : a≤d) (hscale : A₀*d=L*a)
    (hslack : A₀<A) :
    ∀ t≥2*D+1,∀ r x, x≤(2^(t^L)+2)^D →
      Guard a d r x → r≤2^(t^A) := by
  intro t ht r x hx hg
  have ht1 : 1≤t := by omega
  have h := guarded_fan_le hd had hscale (C:=2*D+1) (by omega) ht1
    (polynomial_host_bitlength ht1 hx) hg
  have hh : (2*D+1)*t^A₀≤t^A := by
    calc
      _≤t*t^A₀ := Nat.mul_le_mul_right _ ht
      _=t^(A₀+1) := by rw [pow_succ,Nat.mul_comm]
      _≤_ := Nat.pow_le_pow_right (by omega) (by omega)
  exact h.trans (Nat.pow_le_pow_right (by decide) hh)

#print axioms triple_ratio_scales
#print axioms polynomial_host_bitlength
#print axioms eventual_source_guard_cap
end ATG.GuardedRationalScales
