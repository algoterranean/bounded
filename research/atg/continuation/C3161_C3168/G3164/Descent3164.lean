import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
namespace ATG.Descent3164

/-- Fixed by Frobenius after normalized lines are permuted. -/
theorem sq_list_add {R:Type*}[CommRing R](h2:(2:R)=0)(xs:List R):
    xs.sum*xs.sum=(xs.map (fun x=>x*x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons,List.map_cons]
    calc
      (x+xs.sum)*(x+xs.sum)=x*x+xs.sum*xs.sum+(2:R)*x*xs.sum:=by ring
      _=x*x+(xs.map (fun x=>x*x)).sum:=by rw [ih,h2];ring

theorem frobenius_sum_fixed {R:Type*}[CommRing R](h2:(2:R)=0)(xs:List R)
    (h:(xs.map (fun x=>x*x)).Perm xs):
    xs.sum*xs.sum=xs.sum := by
  rw [sq_list_add h2,h.sum_eq]

/-- Given invertible U,V, the normalized slice becomes a conjugated
    diagonal matrix; factor normalization has no division inside IPS. -/
theorem normal_slice {R I:Type*}[CommRing R][Fintype I][DecidableEq I]
    (U Ui V Vi:Matrix I I R)(c:I→R)(hu:Ui*U=1):
    (Vi*Ui)*(U*Matrix.diagonal c*V)=Vi*Matrix.diagonal c*V := by
  calc
    _ = Vi*(Ui*U)*Matrix.diagonal c*V := by noncomm_ring
    _ = _ := by rw [hu];simp

theorem idem_slice_iff {R I:Type*}[CommRing R][Fintype I][DecidableEq I]
    (V Vi:Matrix I I R)(c:I→R)(hv:V*Vi=1)(hi:Vi*V=1):
    (Vi*Matrix.diagonal c*V)*(Vi*Matrix.diagonal c*V)=Vi*Matrix.diagonal c*V
    ↔ ∀ i,c i*c i=c i := by
  have h : (Vi*Matrix.diagonal c*V)*(Vi*Matrix.diagonal c*V) =
      Vi*(Matrix.diagonal c*Matrix.diagonal c)*V := by
    calc
      _ = Vi*Matrix.diagonal c*(V*Vi)*Matrix.diagonal c*V := by noncomm_ring
      _ = _ := by rw [hv];simp [Matrix.mul_assoc]
  rw [h]
  constructor
  · intro he
    have hh:=congrArg (fun X=>V*X*Vi) he
    have cancel (D:Matrix I I R):V*(Vi*D*V)*Vi=D := by
      calc
        _=(V*Vi)*D*(V*Vi):=by noncomm_ring
        _=_:=by rw [hv];simp
    change V*(Vi*(Matrix.diagonal c*Matrix.diagonal c)*V)*Vi = V*(Vi*Matrix.diagonal c*V)*Vi at hh
    rw [cancel,cancel,Matrix.diagonal_mul_diagonal] at hh
    intro i
    simpa using (congrFun (congrFun hh i) i)
  · intro hc
    rw [Matrix.diagonal_mul_diagonal]
    have hh:(fun i=>c i*c i)=c:=funext hc
    rw [hh]

theorem field_idempotent {K:Type*}[Field K](c:K)(h:c*c=c):c=0∨c=1 := by
  have h0:c*(c-1)=0:=by rw [mul_sub,mul_one,h,sub_self]
  rcases mul_eq_zero.mp h0 with h0|h0
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h0)

theorem mixed_adjugate_factor {R I:Type*}[CommRing R][Fintype I][DecidableEq I]
    (U V D E F:Matrix I I R):
    (U*E*V)*(U*D*V).adjugate*(U*F*V)=
      (U.det*V.det) • (U*E*D.adjugate*F*V) := by
  rw [Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib]
  calc
    _=U*E*(V*V.adjugate)*D.adjugate*(U.adjugate*U)*F*V:=by noncomm_ring
    _=_:=by rw [Matrix.mul_adjugate,Matrix.adjugate_mul];simp [Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_comm,mul_left_comm]

/-- Square saturation geometric commutator identity, no Boolean equations. -/
theorem diagonal_commutator {R I:Type*}[CommRing R][Fintype I][DecidableEq I]
    (U V:Matrix I I R)(d e f:I→R):
    (U*Matrix.diagonal e*V)*(U*Matrix.diagonal d*V).adjugate*(U*Matrix.diagonal f*V)=
    (U*Matrix.diagonal f*V)*(U*Matrix.diagonal d*V).adjugate*(U*Matrix.diagonal e*V) := by
  rw [mixed_adjugate_factor,mixed_adjugate_factor,Matrix.adjugate_diagonal]
  let p := fun l:I=>∏ h∈Finset.univ.erase l,d h
  change (U.det*V.det) • (U*Matrix.diagonal e*Matrix.diagonal p*Matrix.diagonal f*V)=
    (U.det*V.det) • (U*Matrix.diagonal f*Matrix.diagonal p*Matrix.diagonal e*V)
  have he : U*Matrix.diagonal e*Matrix.diagonal p*Matrix.diagonal f*V=
      U*(Matrix.diagonal e*Matrix.diagonal p*Matrix.diagonal f)*V:=by noncomm_ring
  have hf : U*Matrix.diagonal f*Matrix.diagonal p*Matrix.diagonal e*V=
      U*(Matrix.diagonal f*Matrix.diagonal p*Matrix.diagonal e)*V:=by noncomm_ring
  rw [he,hf]
  simp [Matrix.diagonal_mul_diagonal,mul_comm,mul_left_comm]

#print axioms frobenius_sum_fixed
#print axioms normal_slice
#print axioms idem_slice_iff
#print axioms field_idempotent
#print axioms mixed_adjugate_factor
#print axioms diagonal_commutator
end ATG.Descent3164
