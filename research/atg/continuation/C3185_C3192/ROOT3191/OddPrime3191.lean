import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
namespace ATG.OddPrime3191
theorem odd_telescope_three {R:Type*}[Ring R](D E:R):
  (D+E)^3-(D+E)-(D^3-D)=E*D^2+(D+E)*E*D+((D+E)^2-1)*E := by noncomm_ring
theorem odd_telescope_five {R:Type*}[Ring R](D E:R):
  (D+E)^5-(D+E)-(D^5-D)=E*D^4+(D+E)*E*D^3+(D+E)^2*E*D^2+(D+E)^3*E*D+((D+E)^4-1)*E := by noncomm_ring
theorem karatsuba {R:Type*}[CommRing R](a b c d:R):
  (a+b)*(c+d)-a*c-b*d=a*d+b*c := by ring
theorem split_plus {R:Type*}[CommRing R](a b c d z:R):
  (a+z*b)*(c+z*d)+(a-z*b)*(c-z*d)=2*(a*c+z^2*b*d) := by ring
theorem split_minus {R:Type*}[CommRing R](a b c d z:R):
  (a+z*b)*(c+z*d)-(a-z*b)*(c-z*d)=2*z*(a*d+b*c) := by ring
theorem generic_budget (p q:Nat)(hp:3≤p)(hq:0<q):
  (3*p+5)*q-(3*p+4)*q=q ∧
  (4*p+5)*q-(3*p+5)*q=p*q ∧
  (3*p+5)*q-3*(p+1)*q=2*q ∧
  (2*p-1)*q<(2*p+1)*q ∧ 2*q<(p+2)*q := by
  have h1 : 2*p-1+2=2*p+1 := by omega
  have h2 : (2*p-1)*q+2*q=(2*p+1)*q := by
    rw [← Nat.add_mul,h1]
  have h3 : (3*p+5)*q=3*(p+1)*q+2*q := by ring
  have h4 : (3*p+5)*q=(3*p+4)*q+q := by ring
  have h5 : (4*p+5)*q=(3*p+5)*q+p*q := by ring
  have h6 : (p+2)*q=p*q+2*q := by ring
  have hz : 0<p*q := Nat.mul_pos (by omega) hq
  omega
theorem restricted_degree_gap (q:Nat)(hq:16≤q) :
    q/4+3 < q/2+1 := by omega
#print axioms odd_telescope_three
#print axioms odd_telescope_five
#print axioms karatsuba
#print axioms split_plus
#print axioms split_minus
#print axioms generic_budget
#print axioms restricted_degree_gap
end ATG.OddPrime3191
