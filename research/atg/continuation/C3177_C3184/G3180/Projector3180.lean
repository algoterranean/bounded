import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.NoncommRing
namespace ATG.Projector3180

/-- Exact rank-c correction in a ring, with central determinant factor.
    No Boolean equations discarded before their explicit correction. -/
theorem correction {R:Type*}[Ring R](a D E W:R)(ha:Commute a E)
    (h2:∀ x:R,x+x=0):
    a*(E*W*E+a*E)+a*a*(E*E+E)+E*W*(D*D+D)*W*E =
      a*E*(a+D*W)*E + E*(a+W*D)*(1+D)*W*E := by
  have he:E*a=a*E:=ha.eq.symm
  calc
    _ = a*E*W*E+a*a*E*E+E*W*(D*D+D)*W*E+(a*a*E+a*a*E) := by noncomm_ring
    _ = a*E*W*E+a*a*E*E+E*W*(D*D+D)*W*E := by rw [h2,add_zero]
    _ = a*E*W*E+a*a*E*E+E*W*(D*D+D)*W*E+(a*E*D*W*E+a*E*D*W*E) := by rw [h2,add_zero]
    _ = a*(E*a)*E+a*E*D*W*E+(E*a)*W*E+(E*a)*D*W*E+E*W*(D*D+D)*W*E := by rw [he];noncomm_ring
    _ = _ := by noncomm_ring

/-- The two rectangular inverse-based maps are projections, even if D is
    arbitrary (not assumed invertible or Boolean). This is used only in
    the fraction-field rank proof, never in circuit evaluation. -/
theorem projector_right {R I J:Type*}[CommRing R]
    [Fintype I][Fintype J][DecidableEq I][DecidableEq J]
    (U:Matrix I J R)(V:Matrix J I R)(D:Matrix J J R)(Ai:Matrix I I R)
    (h:Ai*(U*D*V)=1):
    (V*Ai*U*D)*(V*Ai*U*D)=V*Ai*U*D := by
  calc
    _= V*(Ai*(U*D*V))*Ai*U*D := by simp [Matrix.mul_assoc]
    _= _ := by rw [h];simp

theorem projector_left {R I J:Type*}[CommRing R]
    [Fintype I][Fintype J][DecidableEq I][DecidableEq J]
    (U:Matrix I J R)(V:Matrix J I R)(D:Matrix J J R)(Ai:Matrix I I R)
    (h:Ai*(U*D*V)=1):
    (D*V*Ai*U)*(D*V*Ai*U)=D*V*Ai*U := by
  calc
    _= D*V*(Ai*(U*D*V))*Ai*U := by simp [Matrix.mul_assoc]
    _= _ := by rw [h];simp

theorem ips_assembly {R:Type*}[CommRing R](x:R)(h:∀ y:R,y+y=0):
    x+x=0 ∧ 1+0=1:=⟨h x,add_zero _⟩

#print axioms correction
#print axioms projector_right
#print axioms projector_left
#print axioms ips_assembly
end ATG.Projector3180
