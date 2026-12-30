import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace ATG.G2692

def acc (B r d c:Int) : Nat→Int
  | 0 => c
  | n+1 => acc B r d c n+(r+(n:Int)*d)*B^n

def carry (B r d c:Int) : Nat→Int
  | 0 => c
  | n+1 => (carry B r d c n+r+(n:Int)*d)/B

def coefficient (B r d:Int) (n:Nat):Int :=
  (r+(n:Int)*d)*(B-1)-d*B

def correction (B r d c:Int):Int :=
  (B-1)^2*c-r*(B-1)+d*B

/-- Exact signed closed accumulator identity, no floating point and
no approximate attenuation claim. -/
theorem closed_acc (B r d c:Int) (n:Nat) :
    (B-1)^2*acc B r d c n=coefficient B r d n*B^n+correction B r d c := by
  induction n with
  | zero => simp [acc,coefficient,correction]
  | succ n ih =>
    simp only [acc]
    rw [pow_succ B n,mul_add,ih]
    unfold coefficient
    push_cast
    ring

theorem carry_acc (B r d c:Int) (n:Nat) (hB:0<B) :
    carry B r d c n=acc B r d c n/B^n := by
  induction n with
  | zero => simp [carry,acc]
  | succ n ih =>
    simp only [carry,acc,pow_succ]
    rw [ih,←Int.ediv_ediv_of_nonneg (pow_nonneg hB.le _)]
    rw [show acc B r d c n+(r+(n:Int)*d)*B^n =
      acc B r d c n+B^n*(r+(n:Int)*d) by ring]
    rw [Int.add_mul_ediv_left _ _ (pow_ne_zero _ hB.ne')]
    congr 1
    ring

/-- A bounded signed correction less than one denominator-grid step
cannot cross a noninteger floor cell. Negative correction selects
ceil-minus-one; positive selects ordinary floor. Q permits subwindows. -/
theorem floor_correction (D Q M A H P:Int)
    (hD:0<D) (hQ:0<Q) (hM:0<M)
    (hH:-M<H ∧ H<M) (he:D*P=A*M+H) :
    P/(Q*M)=if H<0 then (A-1)/(D*Q) else A/(D*Q) := by
  have hDQ:0<D*Q:=mul_pos hD hQ
  have hQM:0<Q*M:=mul_pos hQ hM
  by_cases hn:H<0
  · rw [if_pos hn]
    let z:=(A-1)/(D*Q)
    have hlo:z*(D*Q)≤A-1:=Int.ediv_mul_le _ hDQ.ne'
    have hhi:A-1<z*(D*Q)+D*Q:=(Int.ediv_le_iff_le_mul hDQ).mp (le_refl z)
    have hloM:=mul_le_mul_of_nonneg_right hlo hM.le
    have hhiM:=mul_le_mul_of_nonneg_right (show A≤(z+1)*(D*Q) by linarith [show (z+1)*(D*Q)=z*(D*Q)+D*Q by ring]) hM.le
    have hp1:D*(z*(Q*M))≤D*P:=by
      rw [he]
      nlinarith [show D*(z*(Q*M))=z*(D*Q)*M by ring]
    have hp2:D*P<D*((z+1)*(Q*M)):=by
      rw [he]
      nlinarith [show D*((z+1)*(Q*M))=(z+1)*(D*Q)*M by ring]
    have hl: z≤P/(Q*M):=(Int.le_ediv_iff_mul_le hQM).mpr ((Int.mul_le_mul_left hD).mp hp1)
    have hh:P/(Q*M)<z+1:=(Int.ediv_lt_iff_lt_mul hQM).mpr ((Int.mul_lt_mul_left hD).mp hp2)
    omega
  · rw [if_neg hn]
    let z:=A/(D*Q)
    have hlo:z*(D*Q)≤A:=Int.ediv_mul_le _ hDQ.ne'
    have hhi:A<z*(D*Q)+D*Q:=(Int.ediv_le_iff_le_mul hDQ).mp (le_refl z)
    have hloM:=mul_le_mul_of_nonneg_right hlo hM.le
    have hhiM:=mul_le_mul_of_nonneg_right (show A+1≤(z+1)*(D*Q) by linarith [show (z+1)*(D*Q)=z*(D*Q)+D*Q by ring]) hM.le
    have hp1:D*(z*(Q*M))≤D*P:=by
      rw [he]
      nlinarith [show D*(z*(Q*M))=z*(D*Q)*M by ring]
    have hp2:D*P<D*((z+1)*(Q*M)):=by
      rw [he]
      nlinarith [show D*((z+1)*(Q*M))=(z+1)*(D*Q)*M by ring]
    have hl:z≤P/(Q*M):=(Int.le_ediv_iff_mul_le hQM).mpr ((Int.mul_le_mul_left hD).mp hp1)
    have hh:P/(Q*M)<z+1:=(Int.ediv_lt_iff_lt_mul hQM).mpr ((Int.mul_lt_mul_left hD).mp hp2)
    omega

/-- Exact whole-segment carry after bounded correction disappears. -/
theorem jump (B r d c:Int) (n:Nat) (hB:1<B)
    (hH:-B^n<correction B r d c ∧ correction B r d c<B^n) :
    carry B r d c n=
      if correction B r d c<0
      then (coefficient B r d n-1)/(B-1)^2
      else coefficient B r d n/(B-1)^2 := by
  rw [carry_acc B r d c n (by omega)]
  have hD:0<(B-1)^2:=pow_pos (by omega) _
  have hP:0<B^n:=pow_pos (by omega) _
  simpa using floor_correction ((B-1)^2) 1 (B^n)
    (coefficient B r d n) (correction B r d c) (acc B r d c n)
    hD (by decide) hP hH (closed_acc B r d c n)

/-- Within-digit carry of affine lower residues L_j = x+j*y.
Floor commutation removes the intermediate carry rounding. -/
theorem inner_jump (B r d c Q x y:Int) (n:Nat) (hB:1<B) (hQ:0<Q)
    (hH:-B^n<correction B r d c ∧ correction B r d c<B^n) :
    (x+(n:Int)*y+carry B r d c n)/Q=
      if correction B r d c<0
      then (((B-1)^2*(x+(n:Int)*y)+coefficient B r d n)-1)/((B-1)^2*Q)
      else ((B-1)^2*(x+(n:Int)*y)+coefficient B r d n)/((B-1)^2*Q) := by
  let L:=x+(n:Int)*y
  have hP:0<B^n:=pow_pos (by omega) _
  have hD:0<(B-1)^2:=pow_pos (by omega) _
  have he:((B-1)^2)*(L*B^n+acc B r d c n)=
      ((B-1)^2*L+coefficient B r d n)*B^n+correction B r d c:=by
    rw [mul_add,closed_acc]
    ring
  have h:=floor_correction ((B-1)^2) Q (B^n)
    ((B-1)^2*L+coefficient B r d n) (correction B r d c)
    (L*B^n+acc B r d c n) hD hQ hP hH he
  rw [mul_comm Q (B^n),←Int.ediv_ediv_of_nonneg hP.le] at h
  rw [add_comm, mul_comm L (B^n), Int.add_mul_ediv_left _ _ hP.ne',
      ←carry_acc B r d c n (by omega),add_comm] at h
  exact h

#print axioms closed_acc
#print axioms carry_acc
#print axioms floor_correction
#print axioms jump
#print axioms inner_jump
end ATG.G2692
