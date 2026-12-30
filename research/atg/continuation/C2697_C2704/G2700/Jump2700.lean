import PolyCarry2700
import CarryJump2692
namespace ATG.G2700

def binom2 (j:Int):Int := j*(j-1)/2
theorem binom2_delta (j:Int) : binom2 (j+1)=binom2 j+j := by
  unfold binom2
  rw [show (j+1)*(j+1-1)=j*(j-1)+2*j by ring,
      Int.add_mul_ediv_left _ _ (by decide : (2:Int)≠0)]

theorem newton_quad_diff (a b c:Int) (j:Int) :
    iterDelta 3 (fun z=>a+b*z+c*binom2 z) j=0 := by
  simp only [iterDelta,delta]
  repeat rw [binom2_delta]
  ring

theorem polynomial_jump (B:Int) (q:Nat) (R:Int→Int) (c:Int)
    (hB:1<B) (hr:∀ j,iterDelta (q+1) R j=0) (n:Nat)
    (hH:-B^n<correction B q R c ∧ correction B q R c<B^n) :
    carry B R c n=
      if correction B q R c<0
      then (numerator B q R n-1)/(B-1)^(q+1)
      else numerator B q R n/(B-1)^(q+1) := by
  rw [carry_acc B R c (by omega)]
  have hD:0<(B-1)^(q+1):=pow_pos (by omega) _
  have hP:0<B^n:=pow_pos (by omega) _
  simpa using ATG.G2692.floor_correction ((B-1)^(q+1)) 1 (B^n)
    (numerator B q R n) (correction B q R c) (acc B R c n)
    hD (by decide) hP hH (closed_acc B q R c hr n)

/-- L is actual weighted low-window raw columns; when polynomial,
the entire inner carry portfolio is a polynomial floor, not per-bit guess. -/
theorem polynomial_inner (B Q:Int) (q:Nat) (R L:Int→Int) (c:Int)
    (hB:1<B) (hQ:0<Q) (hr:∀ j,iterDelta (q+1) R j=0) (n:Nat)
    (hH:-B^n<correction B q R c ∧ correction B q R c<B^n) :
    (L n+carry B R c n)/Q=
      if correction B q R c<0
      then (((B-1)^(q+1)*L n+numerator B q R n)-1)/((B-1)^(q+1)*Q)
      else ((B-1)^(q+1)*L n+numerator B q R n)/((B-1)^(q+1)*Q) := by
  have hP:0<B^n:=pow_pos (by omega) _
  have hD:0<(B-1)^(q+1):=pow_pos (by omega) _
  have he:((B-1)^(q+1))*(L n*B^n+acc B R c n)=
      ((B-1)^(q+1)*L n+numerator B q R n)*B^n+correction B q R c:=by
    rw [mul_add,closed_acc B q R c hr]
    ring
  have h:=ATG.G2692.floor_correction ((B-1)^(q+1)) Q (B^n)
    ((B-1)^(q+1)*L n+numerator B q R n) (correction B q R c)
    (L n*B^n+acc B R c n) hD hQ hP hH he
  rw [mul_comm Q (B^n),←Int.ediv_ediv_of_nonneg hP.le] at h
  rw [add_comm, mul_comm (L n) (B^n), Int.add_mul_ediv_left _ _ hP.ne',
      ←carry_acc B R c (by omega),add_comm] at h
  exact h

#print axioms binom2_delta
#print axioms newton_quad_diff
#print axioms polynomial_jump
#print axioms polynomial_inner
end ATG.G2700
