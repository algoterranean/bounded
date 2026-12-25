import GuardedDualCommonSeed
import GuardedRationalSeed

namespace ATG.GuardedDualPrograms
open ATGPaperIIITrace ATG.GuardedRationalScales ATG.GuardedResourcePrograms
open ATG.NonstandardArithmetic Filter
noncomputable section

/-- Uniform strict cap for ANY smaller rational source grant. No equality
    of a chosen host exponent with the rational denominator is needed. -/
theorem arbitrary_guard_cap {a d A L D : Nat} (hd : 0<d) (hslack : L*a<A*d) :
    ∀ t : Nat, t ≥ max 1 ((2*D+1)^a) → ∀ r x : Nat, x ≤ (2^(t^L)+2)^D → Guard a d r x → r ≤ 2^(t^A) := by
  intro t ht r x hx hg
  have ht1 : 1≤t := (le_max_left ..).trans ht
  have hc : (2*D+1)^a≤t := (le_max_right ..).trans ht
  have hp : bitlen r ^ d ≤ (t^A)^d := by
    calc
      _≤bitlen x ^ a := hg.2
      _≤((2*D+1)*t^L)^a := Nat.pow_le_pow_left (polynomial_host_bitlength ht1 hx) _
      _=(2*D+1)^a*t^(L*a) := by rw [mul_pow,←pow_mul]
      _≤t*t^(L*a) := Nat.mul_le_mul_right _ hc
      _=t^(L*a+1) := by rw [pow_succ,Nat.mul_comm]
      _≤t^(A*d) := Nat.pow_le_pow_right (by omega) (by omega)
      _=(t^A)^d := pow_mul .. 
  have hv : bitlen r≤t^A := by
    by_contra! h
    exact (not_lt_of_ge hp) (Nat.pow_lt_pow_left h hd.ne')
  by_cases hr : r=0
  · simp [hr]
  · exact ((bitlen_bracket (Nat.pos_of_ne_zero hr)).1.trans_le
        (Nat.pow_le_pow_right (by decide) hv)).le

def commonHost (L i : Nat) : Nat := 2^((i+1)^L)

theorem commonHost_cap {A L a d : Nat} (hL : 0<L) (hd : 0<d)
    (hslack : L*a<A*d) : NumericalCap (commonHost L) (hostCap A L) a d := by
  intro D
  apply (eventually_above (max 1 ((2*D+1)^a))).mono
  intro i hi r x hx hg
  unfold commonHost at hx ⊢
  rw [hostCap_at hL]
  exact arbitrary_guard_cap hd hslack (i+1) (by omega) r x hx hg

def groupLength (m B L n : Nat) : Nat := (m-1)*(hostCap B L n+m)

theorem groupLength_at {m B L t : Nat} (hL : 0<L) :
    groupLength m B L (2^(t^L))=(m-1)*(2^(t^B)+m) := by
  simp [groupLength,hostCap_at hL]

/-- Target length enlarged to an exact unary group block multiple. The
    fixed characteristic factor is absorbed strictly below the host. -/
theorem groupLength_bound {m B L t : Nat} (hB : 1≤B) (hBL : B<L)
    (ht : m+3≤t) :
    2*((m-1)*(2^(t^B)+m))≤2^(t^L) := by
  have ht1 : 1≤t := by omega
  have hv : 1≤t^B := Nat.pow_pos (by omega)
  have htB : t≤t^B := by simpa using Nat.pow_le_pow_right (by omega : 0<t) hB
  have hmb : m≤2^(t^B) := (by omega : m≤t).trans
    (htB.trans (Nat.lt_pow_self (by decide : 1<(2:Nat))).le)
  have hpow : m≤2^m := (Nat.lt_pow_self (by decide : 1<(2:Nat))).le
  have hgap : t^B+(m+2)≤t^L := by
    have hh := Nat.pow_le_pow_right (by omega : 0<t) (show B+1≤L from by omega)
    rw [pow_succ] at hh
    have hmul := Nat.mul_le_mul_right (t^B) ht
    have hsmall : m+2≤(m+2)*t^B := by
      simpa using Nat.mul_le_mul_left (m+2) hv
    calc
      t^B+(m+2) ≤ t^B+(m+2)*t^B := Nat.add_le_add_left hsmall _
      _=(m+3)*t^B := by ring
      _≤t*t^B := hmul
      _≤t^L := by simpa [Nat.mul_comm] using hh
  calc
    _≤2*(m*(2^(t^B)*2)) := by
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul (Nat.sub_le ..) (by omega)
    _=m*2^(t^B+2) := by rw [pow_succ,pow_succ]; ring
    _≤2^m*2^(t^B+2) := Nat.mul_le_mul_right _ hpow
    _=2^(t^B+(m+2)) := by rw [←pow_add]; congr 1; omega
    _≤_ := Nat.pow_le_pow_right (by decide) hgap

theorem groupLength_guard {m B L b e t : Nat} (hB : 1≤B) (hBL : B<L)
    (hscale : B*e<L*b) (ht : m+3≤t) (he : 2^e≤t) :
    Guard b e ((m-1)*(2^(t^B)+m)) (2^(t^L)+2) := by
  have hr := groupLength_bound (m:=m) hB hBL ht
  have htB : t≤t^B := by simpa using Nat.pow_le_pow_right (by omega : 0<t) hB
  have hmb : m≤2^(t^B) := (by omega : m≤t).trans
    (htB.trans (Nat.lt_pow_self (by decide : 1<(2:Nat))).le)
  have hm : m≤2^m := (Nat.lt_pow_self (by decide : 1<(2:Nat))).le
  have hlength : (m-1)*(2^(t^B)+m)<2^(t^B+m+2) := by
    calc
      _≤m*(2^(t^B)*2) := Nat.mul_le_mul (Nat.sub_le ..) (by omega)
      _=m*2^(t^B+1) := by rw [pow_succ]
      _≤2^m*2^(t^B+1) := Nat.mul_le_mul_right _ hm
      _=2^(t^B+m+1) := by rw [←pow_add]; congr 1; omega
      _<_ := Nat.pow_lt_pow_right (by decide) (by omega)
  have hu := bitlen_le_of_lt_pow hlength
  have hh : t^B+m+2≤2*t^B := by omega
  have hhost : t^L≤bitlen (2^(t^L)+2) := by
    have h := bitlen_ge_of_pow_le (show 2^(t^L)≤2^(t^L)+2 by omega)
    omega
  refine ⟨by omega,?_⟩
  calc
    _≤(2*t^B)^e := Nat.pow_le_pow_left (hu.trans hh) _
    _=2^e*t^(B*e) := by rw [mul_pow,←pow_mul]
    _≤t*t^(B*e) := Nat.mul_le_mul_right _ he
    _=t^(B*e+1) := by rw [pow_succ,Nat.mul_comm]
    _≤t^(L*b) := Nat.pow_le_pow_right (by omega) (by omega)
    _=(t^L)^b := pow_mul ..
    _≤_ := Nat.pow_le_pow_left hhost _

theorem common_group_guard {m B L b e : Nat} (hB : 1≤B) (hBL : B<L)
    (hscale : B*e<L*b) :
    ∀ᶠ i in (U : Filter Nat),
      Guard b e (min (groupLength m B L (commonHost L i)) (commonHost L i+2)) (commonHost L i+2) := by
  apply (eventually_above (max (m+3) (2^e))).mono
  intro i hi
  have ht : m+3 ≤ i+1 := by omega
  have he : 2^e ≤ i+1 := by omega
  unfold commonHost
  rw [groupLength_at (by omega : 0<L)]
  have hb := groupLength_bound (m:=m) hB hBL ht
  rw [min_eq_left (by omega)]
  exact groupLength_guard hB hBL hscale ht he

#print axioms arbitrary_guard_cap
#print axioms commonHost_cap
#print axioms groupLength_at
#print axioms groupLength_bound
#print axioms groupLength_guard
#print axioms common_group_guard
end
end ATG.GuardedDualPrograms
