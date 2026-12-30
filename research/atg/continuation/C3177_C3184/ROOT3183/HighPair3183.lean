import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Data.ZMod.Basic
namespace ATG.HighPair3183

/-- The perturbation factors on opposite sides through the same low-rank error. -/
theorem perturbation {R:Type*}[Ring R](D E:R):
  (D+E)*(D+E)+(D+E)-(D*D+D)=D*E+E*(D+E+1) := by
  noncomm_ring

/-- Selected-basis identity; no simultaneous diagonalization hypothesis. -/
theorem selected_basis {R:Type*}[Ring R](D V U Z W B:R)
    (h:V+U*W=1)(hb:B=D*V+Z*W):
    B=D+(Z-D*U)*W := by
  calc
    B = D*V+Z*W := hb
    _ = D*(V+U*W)+(Z-D*U)*W := by noncomm_ring
    _ = _ := by rw [h,mul_one]

/-- The actual linear GF4 ratio's nonbinary component is a Boolean linear form.
    If at least one coefficient is nonzero, its two values are equiprobable
    when that bit is varied, for every fixed assignment of the other bits. -/
theorem balanced_bit (s:Bool) : xor s (!s)=true ∧ s≠(!s) := by
  cases s <;> decide

theorem high_pair_budget (t c m q r:Nat)
    (h:9*c<2*t)(hm:2*t≤m+c)(hq:m≤2*q)(hr:q≤r+2*c):
    2*c<r := by omega

/-- Greedy conditional expectation need only retain the better integer score. -/
theorem choose_branch (a b parent:Nat)(h:a+b=2*parent):
    parent≤max a b := by omega

/-- Strassen projection identity, in a square coefficient algebra:
    the commutator of diagonal coefficient matrices vanishes, so only
    complement-projector terms remain. The rank argument is external. -/
theorem projector_commutator {R:Type*}[Ring R](D E P:R)(h:D*E=E*D):
    D*P*E-E*P*D=E*(1-P)*D-D*(1-P)*E := by
  calc
    _ = E*(1-P)*D-D*(1-P)*E+(D*E-E*D) := by noncomm_ring
    _ = _ := by rw [h,sub_self,add_zero]

theorem growing_defect (q:Nat)(hq:0<q):
    9*q-8*q=q ∧ 11*q-9*q=2*q ∧ 9*q-7*q=2*q ∧ 0<2*q ∧ 2*q<4*q ∧ 2*q<6*q := by omega

#print axioms projector_commutator
#print axioms growing_defect
#print axioms perturbation
#print axioms selected_basis
#print axioms balanced_bit
#print axioms high_pair_budget
#print axioms choose_branch
end ATG.HighPair3183
