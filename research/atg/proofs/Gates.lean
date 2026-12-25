import Std
/- Edition 26. Scalar consequences only. No claim of a formalized SAT compiler. -/
namespace ATGGates

theorem firstVisit (z deficit : Nat) (hz : z ≤ deficit) (h : deficit = 0) :
    z = 0 := by omega

theorem available (D C n : Nat) (h : 2*D*(C+1) ≤ n) :
    D+2*D*C ≤ n := by
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

theorem reserved (T old D C n a Q : Nat) (early : T < old+D+2*D*C)
    (fits : D+2*D*C ≤ n) (gap : old+n+a ≤ Q) : T+a ≤ Q := by omega

theorem crtRound (num r t : Int)
    (lo : 8*t*r-t < num) (hi : num < 8*t*r+2*t) :
    8*t*r ≤ num+4*t ∧ num+4*t < 8*t*r+8*t := by omega

theorem carry (old ones bit t : Int) (hc : -1 ≤ old ∧ old ≤ t)
    (ho : 0 ≤ ones ∧ ones ≤ t) (hb : 0 ≤ bit ∧ bit ≤ 1) :
    -1 ≤ (old+ones-bit)/2 ∧ (old+ones-bit)/2 ≤ t := by omega

theorem projection (r q h observed extra : Nat)
    (obs : q+h ≤ observed+1) (rest : r+1 ≤ extra+q) :
    r+h ≤ observed+extra := by omega

theorem exactBlocks (t j h : Nat) (hj : j ≤ t) :
    (t-j)*(h+1)+j*(h+2) = t*h+(t+j) := by
  have he := congrArg (fun x : Nat => x*h) (Nat.sub_add_cancel hj)
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at *
  omega

theorem clauses (t j p : Nat) (hj : j ≤ t) :
    (t-j)*p+j*(p+p) = (t+j)*p := by
  have he := congrArg (fun x : Nat => x*p) (Nat.sub_add_cancel hj)
  simp only [Nat.mul_add, Nat.add_mul] at *
  omega

theorem rankAfter (g D r p : Nat) (hp : p = min r g)
    (hi : D < r-p) : g+D+1 ≤ r := by omega

theorem dispatch (gate active total : Nat)
    (hg : gate ≤ total) (ha : active ≤ total) : max gate active ≤ total := by omega

#print axioms firstVisit
#print axioms available
#print axioms reserved
#print axioms crtRound
#print axioms carry
#print axioms projection
#print axioms exactBlocks
#print axioms clauses
#print axioms rankAfter
#print axioms dispatch
end ATGGates
