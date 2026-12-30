import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace ATG.G2692

/-- A strict feasible interval of intercepts for a fixed rational slope
S/d. The midpoint with common denominator 2d realizes every target floor
in the finite segment. This is exact integer arithmetic. -/
theorem midpoint_sample (d S lo hi:Int) (y:Nat→Int) (n:Nat)
    (hd:0<d) (hh:lo<hi)
    (hlo:∀ j<n,d*y j-S*(j:Int)≤lo)
    (hhi:∀ j<n,hi≤d*(y j+1)-S*(j:Int)) :
    ∀ j<n, (2*S*(j:Int)+lo+hi)/(2*d)=y j := by
  intro j hj
  have h1:=hlo j hj
  have h2:=hhi j hj
  have hd':0<2*d:=by omega
  have hleft : y j*(2*d)≤2*S*(j:Int)+lo+hi:=by linarith
  have hright : 2*S*(j:Int)+lo+hi<(y j+1)*(2*d):=by linarith
  have hl: y j≤(2*S*(j:Int)+lo+hi)/(2*d):=(Int.le_ediv_iff_mul_le hd').mpr hleft
  have hr: (2*S*(j:Int)+lo+hi)/(2*d)<y j+1:=(Int.ediv_lt_iff_lt_mul hd').mpr hright
  omega

/-- For two exact ordered rational endpoint bounds L=a/l < U=b/u,
their midpoint has numerator a*u+b*l and positive denominator 2*l*u.
This is the cross-multiplied strict sample, without real approximations. -/
theorem slope_midpoint (a b l u:Int) (hl:0<l) (hu:0<u)
    (h:a*u<b*l) :
    a*(2*l*u)<(a*u+b*l)*l ∧
    (a*u+b*l)*u<b*(2*l*u) := by
  constructor
  · have h' := mul_lt_mul_of_pos_right h hl
    nlinarith
  · have h' := mul_lt_mul_of_pos_right h hu
    nlinarith

theorem denominator_budget (l u n:Nat) (hl:l≤n) (hu:u≤n) :
    2*(2*l*u)≤4*n^2 := by
  have hm:=Nat.mul_le_mul hl hu
  nlinarith

/-- If the sample includes j=0, the intercept numerator is bounded by
the same actual output range, rather than by an arbitrary hidden magnitude. -/
theorem intercept_budget (D P C:Int) (hD:0<D) (hC:0≤C)
    (h:0≤P/D ∧ P/D≤C) :
    0≤P ∧ P<(C+1)*D := by
  constructor
  · have :=(Int.le_ediv_iff_mul_le hD).mp h.1
    simpa using this
  · have :=(Int.ediv_le_iff_le_mul hD).mp h.2
    linarith

#print axioms midpoint_sample
#print axioms slope_midpoint
#print axioms denominator_budget
#print axioms intercept_budget
end ATG.G2692
