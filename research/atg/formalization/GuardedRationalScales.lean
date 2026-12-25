import PaperIIITrace
import OppositeModAsymptotic

/-! Exact natural arithmetic scale bounds for literal rational
bitlength guards. Source fan-in uses the smaller rational cutoff; a
strict intermediate exponent gives room for the shifted hard target
including all q suffix bits. -/
namespace ATG.GuardedRationalScales
open ATGPaperIIITrace

theorem guarded_bitlength_le {a d A L C t r x : Nat}
    (hd : 0<d) (had : a≤d) (hscale : A*d=L*a)
    (hC : 1≤C) (ht : 1≤t) (hhost : bitlen x≤C*t^L)
    (hg : Guard a d r x) : bitlen r≤C*t^A := by
  have hpow : (bitlen r)^d≤(C*t^A)^d := by
    calc
      _≤(bitlen x)^a := hg.2
      _≤(C*t^L)^a := Nat.pow_le_pow_left hhost _
      _=C^a*t^(L*a) := by rw [mul_pow,←pow_mul]
      _≤C^d*t^(A*d) := by
        rw [hscale]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) had)
      _=(C*t^A)^d := by rw [mul_pow,←pow_mul]
  by_contra! h
  exact (not_lt_of_ge hpow) (Nat.pow_lt_pow_left h hd.ne')

theorem guarded_fan_le {a d A L C t r x : Nat}
    (hd : 0<d) (had : a≤d) (hscale : A*d=L*a)
    (hC : 1≤C) (ht : 1≤t) (hhost : bitlen x≤C*t^L)
    (hg : Guard a d r x) : r≤2^(C*t^A) := by
  by_cases hr : r=0
  · simp [hr]
  · exact ((bitlen_bracket (Nat.pos_of_ne_zero hr)).1.trans_le
      (Nat.pow_le_pow_right (by decide) (guarded_bitlength_le hd had hscale hC ht hhost hg))).le

theorem host_bitlength (t L : Nat) : bitlen (2^(t^L))=t^L+1 := by
  have hl := bitlen_ge_of_pow_le (show 2^(t^L)≤2^(t^L) from le_rfl)
  have hu := bitlen_le_of_lt_pow (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self (t^L)))
  omega

theorem target_guard {b e B L t q : Nat}
    (hB : 1≤B) (hBL : B<L) (hscale : B*e<L*b)
    (ht : 2≤t) (hq : q<t) (he : 2^e≤t) :
    Guard b e (2^(t^B)+q) (2^(t^L)) := by
  have htB : t≤t^B := by simpa using (Nat.pow_le_pow_right (by omega : 0<t) hB)
  have hpq : q<2^(t^B) := hq.trans (htB.trans_lt (Nat.lt_pow_self (by decide : 1<2)))
  have hr : 2^(t^B)+q<2^(t^B+1) := by rw [pow_succ]; omega
  have hL : t^B+1≤t^L := by
    have h := Nat.pow_le_pow_right (by omega : 0<t) (show B+1≤L from by omega)
    rw [pow_succ] at h
    have hb : 1≤t^B := Nat.pow_pos (by omega)
    nlinarith
  refine ⟨hr.le.trans (Nat.pow_le_pow_right (by decide) hL),?_⟩
  have hu := bitlen_le_of_lt_pow hr
  have h2 : t^B+1≤2*t^B := by have hb : 1≤t^B := Nat.pow_pos (by omega); omega
  rw [host_bitlength]
  calc
    _≤(t^B+1)^e := Nat.pow_le_pow_left hu _
    _≤(2*t^B)^e := Nat.pow_le_pow_left h2 _
    _=2^e*t^(B*e) := by rw [mul_pow,←pow_mul]
    _≤t*t^(B*e) := Nat.mul_le_mul_right _ he
    _=t^(B*e+1) := by rw [pow_succ,Nat.mul_comm]
    _≤t^(L*b) := Nat.pow_le_pow_right (by omega) (by omega)
    _=(t^L)^b := pow_mul _ _ _
    _≤(t^L+1)^b := Nat.pow_le_pow_left (by omega) _

/-- Given a/d<b/e<1 with positive a,d,e, the simultaneous integer
scales 2ae < ae+bd < 2de are strictly ordered. -/
theorem strict_ratio_scales {a d b e : Nat}
    (ha : 0<a) (hd : 0<d) (he : 0<e) (hab : a*e<b*d) (hb : b<e) :
    let A := 2*a*e
    let B := a*e+b*d
    let L := 2*d*e
    1≤A ∧ A<B ∧ B<L ∧ A*d=L*a ∧ B*e<L*b := by
  dsimp
  constructor
  · exact Nat.mul_pos (Nat.mul_pos (by decide) ha) he
  · refine ⟨by nlinarith,?_,by ring,?_⟩
    · have hm := Nat.mul_lt_mul_of_pos_right hb hd
      nlinarith
    · have hm := Nat.mul_lt_mul_of_pos_right hab he
      nlinarith

#print axioms guarded_bitlength_le
#print axioms guarded_fan_le
#print axioms host_bitlength
#print axioms target_guard
#print axioms strict_ratio_scales
end ATG.GuardedRationalScales
