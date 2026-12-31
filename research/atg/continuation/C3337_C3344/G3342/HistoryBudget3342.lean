import Std
namespace G3342

-- Historical physical first-record and clipped clock lengths. The
-- full elapsed t, not the declared ordinary exponent, is paid.
def traceLen (q b n t:Nat):Nat :=
  (q+2)*b+(t+1)*(q+2+n+2+15*(t+1))+1
def clockLen (d t:Nat):Nat := (d+1)*(t+1)+1

theorem receiptPolynomial (q b n t d:Nat):
    let S:=q+b+n+t+d+4
    traceLen q b n t+clockLen d t≤20*S*S:=by
  dsimp only
  let S:=q+b+n+t+d+4
  have hq:q+2≤S:=by dsimp [S];omega
  have hb:b≤S:=by dsimp [S];omega
  have ht:t+1≤S:=by dsimp [S];omega
  have hn:n+2≤S:=by dsimp [S];omega
  have hd:d+1≤S:=by dsimp [S];omega
  have hs:2≤S:=by dsimp [S];omega
  have hh:=Nat.mul_le_mul hq hb
  have hrow:q+2+n+2+15*(t+1)≤17*S:=by omega
  have hbody:=Nat.mul_le_mul ht hrow
  have hclock:=Nat.mul_le_mul hd ht
  have hss:2≤S*S:=Nat.le_trans hs (Nat.le_mul_of_pos_right S (by omega))
  rw [Nat.mul_comm 17 S,←Nat.mul_assoc] at hbody
  have hbody':(t+1)*(q+2+n+2+15*(t+1))≤17*(S*S):=by
    calc
      _ ≤ S*S*17 := hbody
      _ = _ := by rw [Nat.mul_comm]
  have htarget:20*S*S=20*(S*S):=Nat.mul_assoc ..
  unfold traceLen clockLen
  change (q+2)*b+(t+1)*(q+2+n+2+15*(t+1))+1+((d+1)*(t+1)+1)≤20*S*S
  rw [htarget]
  omega

-- h=8k; if predecessor raw base M obeys M^(16A)≤B, the whole
-- fixed-polynomial-in-prior-cap factor is at most B^k.
theorem predecessorAbsorb (M B A k:Nat)(hM:0<M)(hk:1≤k)
    (sep:M^(16*A)≤B):
    M^(A*(8*k+1))≤B^k:=by
  have hk':8*k+1≤16*k:=by omega
  have hmul:=Nat.mul_le_mul_left A hk'
  have he:A*(16*k)=(16*A)*k:=by
    rw [←Nat.mul_assoc,Nat.mul_comm A 16]
  rw [he] at hmul
  calc
    M^(A*(8*k+1)) ≤ M^((16*A)*k) := Nat.pow_le_pow_right hM hmul
    _ = (M^(16*A))^k := Nat.pow_mul M _ _
    _ ≤ B^k := Nat.pow_le_pow_left sep k

theorem fourFactors (B k a b c d:Nat)(hB:0<B)
    (ha:a≤B^k)(hb:b≤B^k)(hc:c≤B^k)(hd:d≤B^k):
    a*b*c*d≤B^(8*k):=by
  have hm:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd
  have he:B^k*B^k*B^k*B^k=B^(k+k+k+k):=by
    rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
  rw [he] at hm
  exact Nat.le_trans hm (Nat.pow_le_pow_right hB (by omega))

-- Complete abstract cost bound after a universal-search overhead
-- exponent A has absorbed all fixed source polynomial factors.
-- u and v stand for the unary-h work and numeric code admission factors.
theorem lengthProgressive (M B A k u v:Nat)
    (hM:0<M)(hB:0<B)(hk:1≤k)(hA:A≤k)
    (sep:M^(16*A)≤B)(hu:u≤B^k)(hv:v≤B^k):
    u*v*B^A*M^(A*(8*k+1))≤B^(8*k):=
  fourFactors B k u v (B^A) (M^(A*(8*k+1))) hB hu hv
    (Nat.pow_le_pow_right hB hA) (predecessorAbsorb M B A k hM hk sep)

-- More general actual-history threshold, with no length growth
-- requirement if genuine prior physical receipts were cheap.
theorem actualHistoryBudget (B H A k u v:Nat)
    (hB:0<B)(hA:A≤k)(hu:u≤B^k)(hv:v≤B^k)(hh:H^A≤B^k):
    u*v*B^A*H^A≤B^(8*k):=
  fourFactors B k u v (B^A) (H^A) hB hu hv
    (Nat.pow_le_pow_right hB hA) hh

theorem progressiveCannotTimeout (M B A k u v elapsed:Nat)
    (hM:0<M)(hB:0<B)(hk:1≤k)(hA:A≤k)
    (sep:M^(16*A)≤B)(hu:u≤B^k)(hv:v≤B^k)
    (bound:elapsed≤u*v*B^A*M^(A*(8*k+1))):
    ¬B^(8*k)<elapsed:=by
  exact Nat.not_lt_of_ge (Nat.le_trans bound (lengthProgressive M B A k u v hM hB hk hA sep hu hv))

-- The unconditional consequence for an actual timeout: at least one
-- of the specified budget/length hypotheses must fail.
theorem timeoutBudgetEscape (M B A k u v elapsed:Nat)
    (hM:0<M)(hB:0<B)(hk:1≤k)(hA:A≤k)
    (hu:u≤B^k)(hv:v≤B^k)
    (bound:elapsed≤u*v*B^A*M^(A*(8*k+1)))
    (timeout:B^(8*k)<elapsed):
    B<M^(16*A):=by
  apply Nat.lt_of_not_ge
  intro h
  exact progressiveCannotTimeout M B A k u v elapsed hM hB hk hA h hu hv bound timeout

#print axioms receiptPolynomial
#print axioms predecessorAbsorb
#print axioms fourFactors
#print axioms lengthProgressive
#print axioms actualHistoryBudget
#print axioms progressiveCannotTimeout
#print axioms timeoutBudgetEscape
end G3342
