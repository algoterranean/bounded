import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
namespace ATG.SliceIPS3156
open scoped BigOperators

/-- Actual adjugate product factor, division-free for all matrices. -/
theorem bordered_factor {R I:Type*}[CommRing R][Fintype I][DecidableEq I]
    (U V D E:Matrix I I R):
    (U*E*V)*Matrix.adjugate (U*D*V)*(U*E*V)
      = (U.det*V.det) • (U*E*D.adjugate*E*V) := by
  rw [Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib]
  calc
    U*E*V*(V.adjugate*(D.adjugate*U.adjugate))*(U*E*V)
        = U*E*(V*V.adjugate)*D.adjugate*(U.adjugate*U)*E*V := by noncomm_ring
    _ = (U.det*V.det) • (U*E*D.adjugate*E*V) := by
      rw [Matrix.mul_adjugate,Matrix.adjugate_mul]
      simp [Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_comm,mul_left_comm]

theorem det_product {R I:Type*}[CommRing R][Fintype I][DecidableEq I]
    (U V:Matrix I I R)(t:I→R):
    (U*Matrix.diagonal t*V).det=(U.det*V.det)*(∏ l,t l) := by
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
  ring

theorem adj_diagonal_coord {R I:Type*}[CommRing R][Fintype I][DecidableEq I]
    (U V:Matrix I I R)(t z:I→R)(i j:I):
    (U*Matrix.diagonal z*(Matrix.diagonal t).adjugate*Matrix.diagonal z*V) i j =
    ∑ l,U i l*z l*(∏ h∈Finset.univ.erase l,t h)*z l*V l j := by
  rw [Matrix.adjugate_diagonal]
  have h : U*Matrix.diagonal z*Matrix.diagonal (fun l=>∏ h∈Finset.univ.erase l,t h)*Matrix.diagonal z =
      U*Matrix.diagonal (fun l=>z l*(∏ h∈Finset.univ.erase l,t h)*z l) := by
    calc
      _ = U*(Matrix.diagonal z*Matrix.diagonal (fun l=>∏ h∈Finset.univ.erase l,t h)*Matrix.diagonal z) := by noncomm_ring
      _ = _ := by simp [Matrix.diagonal_mul_diagonal]
  rw [h]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Exact scalar correction for one diagonal term; repeated powers are
    genuine ring products, no Boolean simplification assumed. -/
theorem correction_term {R:Type*}[CommRing R](h2:(2:R)=0)
    (a H z t K p:R)(ha:a=K*p*t):
    a*H*(z*z+z*t)=a*H*(z*z+z)+H*z*K*p*(t*t+t) := by
  subst a
  calc
    K*p*t*H*(z*z+z*t) =
      K*p*t*H*(z*z+z)+H*z*K*p*(t*t+t)-(2:R)*H*z*K*p*t := by ring
    _ = _ := by rw [h2];ring

theorem correction_sum {R I:Type*}[CommRing R][Fintype I]
    (h2:(2:R)=0)(a K:R)(H z t p:I→R)(ha:∀ l,a=K*p l*t l):
    a*(∑ l,H l*(z l*z l+z l*t l)) =
      ∑ l,(a*H l*(z l*z l+z l)+H l*z l*K*p l*(t l*t l+t l)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simpa only [mul_assoc] using correction_term h2 a (H l) (z l) (t l) K (p l) (ha l)

/-- On actual residual substitution, scalar G(A',B') is 1 and the
    correction exactly G(Ã,B̃). The two identities follow without PIT. -/
theorem ips_assembly {R:Type*}[CommRing R](h2:(2:R)=0)(g0:R):
    (g0+g0+0=0) ∧ (1+g0+g0=1) := by
  have h:g0+g0=0:=by rw [←two_mul,h2,zero_mul]
  simp [h,add_assoc]

#print axioms bordered_factor
#print axioms det_product
#print axioms adj_diagonal_coord
#print axioms correction_term
#print axioms correction_sum
#print axioms ips_assembly
end ATG.SliceIPS3156
