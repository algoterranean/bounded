import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
namespace ATG.C3123
open scoped BigOperators
variable {F:Type*} [Field F] {n k r:ℕ}

-- Matrix algebra over an arbitrary field, including characteristic 2.
def projection (U:Matrix (Fin n) (Fin k) F) (V:Matrix (Fin k) (Fin n) F)
    (J:Matrix (Fin n) (Fin n) F) : Matrix (Fin k) (Fin k) F := V*J*U

def complement (U:Matrix (Fin n) (Fin k) F) (V:Matrix (Fin k) (Fin n) F)
    (J:Matrix (Fin n) (Fin n) F) : Matrix (Fin k) (Fin k) F := 1-projection U V J

theorem complement_kernel (U:Matrix (Fin n) (Fin k) F) (V:Matrix (Fin k) (Fin n) F)
    (J:Matrix (Fin n) (Fin n) F) (h:U*V*J=1) : U*complement U V J=0 := by
  unfold complement projection
  calc
    U*(1-V*J*U) = U-(U*V*J)*U := by simp [Matrix.mul_sub,Matrix.mul_assoc]
    _ = 0 := by rw [h,Matrix.one_mul,sub_self]

theorem commutator_complement (U:Matrix (Fin n) (Fin k) F) (V:Matrix (Fin k) (Fin n) F)
    (J:Matrix (Fin n) (Fin n) F) (D E:Matrix (Fin k) (Fin k) F) (hd:D*E=E*D) :
    (U*D*V)*J*(U*E*V) - (U*E*V)*J*(U*D*V) =
      U*(E*complement U V J*D-D*complement U V J*E)*V := by
  have hh : D*projection U V J*E-E*projection U V J*D =
      E*complement U V J*D-D*complement U V J*E := by
    unfold complement
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one]
    rw [hd]
    abel
  rw [←hh]
  simp only [projection,Matrix.mul_assoc,Matrix.mul_sub,Matrix.sub_mul]

-- Explicit kernel factorization through r missing dimensions:
-- U=[U0 U1] and generic first n columns U0 invertible.
def front (U:Matrix (Fin n) (Fin (n+r)) F) : Matrix (Fin n) (Fin n) F :=
  fun i j=>U i (Fin.castAdd r j)
def back (U:Matrix (Fin n) (Fin (n+r)) F) : Matrix (Fin n) (Fin r) F :=
  fun i j=>U i (Fin.natAdd n j)
def top (Q:Matrix (Fin (n+r)) (Fin (n+r)) F) : Matrix (Fin n) (Fin (n+r)) F :=
  fun i j=>Q (Fin.castAdd r i) j
def bottom (Q:Matrix (Fin (n+r)) (Fin (n+r)) F) : Matrix (Fin r) (Fin (n+r)) F :=
  fun i j=>Q (Fin.natAdd n i) j

theorem split_kernel (U:Matrix (Fin n) (Fin (n+r)) F) (Q:Matrix (Fin (n+r)) (Fin (n+r)) F) :
    U*Q = front U*top Q + back U*bottom Q := by
  ext i j
  simp [Matrix.mul_apply,front,back,top,bottom,Fin.sum_univ_add]

theorem top_kernel (U:Matrix (Fin n) (Fin (n+r)) F) (Q:Matrix (Fin (n+r)) (Fin (n+r)) F)
    (J0:Matrix (Fin n) (Fin n) F) (hJ:J0*front U=1) (h:U*Q=0) :
    top Q = -(J0*back U)*bottom Q := by
  rw [split_kernel] at h
  have ht : front U*top Q = -(back U*bottom Q) := eq_neg_of_add_eq_zero_left h
  calc
    top Q = J0*(front U*top Q) := by rw [←Matrix.mul_assoc,hJ,Matrix.one_mul]
    _ = -(J0*back U)*bottom Q := by rw [ht,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]

def leftKernel (U:Matrix (Fin n) (Fin (n+r)) F) (J0:Matrix (Fin n) (Fin n) F) :
    Matrix (Fin (n+r)) (Fin r) F :=
  fun i j=>Fin.addCases (fun a=>-(J0*back U) a j) (fun a=>if a=j then 1 else 0) i

theorem exact_kernel_factor (U:Matrix (Fin n) (Fin (n+r)) F) (Q:Matrix (Fin (n+r)) (Fin (n+r)) F)
    (J0:Matrix (Fin n) (Fin n) F) (hJ:J0*front U=1) (h:U*Q=0) :
    Q = leftKernel U J0 * bottom Q := by
  have he:=top_kernel U Q J0 hJ h
  ext i j
  refine Fin.addCases (fun a=>?_) (fun a=>?_) i
  · have h:=congrFun (congrFun he a) j
    simpa [top,Matrix.mul_apply,leftKernel,Matrix.neg_apply] using h
  · simp [Matrix.mul_apply,leftKernel,bottom]

theorem commutator_two_factors (U:Matrix (Fin n) (Fin (n+r)) F)
    (V:Matrix (Fin (n+r)) (Fin n) F) (J J0:Matrix (Fin n) (Fin n) F)
    (D E:Matrix (Fin (n+r)) (Fin (n+r)) F) (hd:D*E=E*D)
    (h:U*V*J=1) (hJ:J0*front U=1) :
    (U*D*V)*J*(U*E*V)-(U*E*V)*J*(U*D*V) =
      (U*E*leftKernel U J0)*(bottom (complement U V J)*D*V) -
      (U*D*leftKernel U J0)*(bottom (complement U V J)*E*V) := by
  rw [commutator_complement U V J D E hd]
  have he:=exact_kernel_factor U (complement U V J) J0 hJ (complement_kernel U V J h)
  -- Rewrite only the two occurrences of Q in LHS, not bottom Q.
  conv_lhs => rw [he]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]

-- Exact determinant vanishing for a selected minor of the difference
-- of two products with inner size r. The two factors concatenate through
-- Fin(r+r), then pad a zero column/row to square.
theorem two_rect_minor_zero (L1 L2:Matrix (Fin n) (Fin r) F)
    (R1 R2:Matrix (Fin r) (Fin n) F)
    (row col:Fin (r+r+1)→Fin n) :
    Matrix.det ((L1*R1-L2*R2).submatrix row col)=0 := by
  let L:Matrix (Fin (r+r+1)) (Fin (r+r)) F :=
    fun i t=>Fin.addCases (fun j=>L1 (row i) j) (fun j=>-(L2 (row i) j)) t
  let Q:Matrix (Fin (r+r)) (Fin (r+r+1)) F :=
    fun t j=>Fin.addCases (fun i=>R1 i (col j)) (fun i=>R2 i (col j)) t
  have he:L*Q=(L1*R1-L2*R2).submatrix row col := by
    ext i j
    simp [L,Q,Matrix.mul_apply,Matrix.submatrix,Fin.sum_univ_add,sub_eq_add_neg]
    have he (x:Fin r) : x.addNat r = Fin.natAdd r x := by
      apply Fin.ext; simp [Nat.add_comm]
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [he x,Fin.addCases_right,Fin.addCases_right,neg_mul]
  let LP:Matrix (Fin (r+r+1)) (Fin (r+r+1)) F :=
    fun i j=>Fin.lastCases 0 (fun t=>L i t) j
  let QP:Matrix (Fin (r+r+1)) (Fin (r+r+1)) F :=
    fun i j=>Fin.lastCases 0 (fun t=>Q t j) i
  have hp:LP*QP=L*Q := by
    ext i j; simp [LP,QP,Matrix.mul_apply,Fin.sum_univ_castSucc]
  have hz:Matrix.det LP=0 :=
    Matrix.det_eq_zero_of_column_eq_zero (Fin.last (r+r)) (fun i=>by simp [LP])
  rw [←he,←hp,Matrix.det_mul,hz,zero_mul]

theorem strassen_minor_zero (U:Matrix (Fin n) (Fin (n+r)) F)
    (V:Matrix (Fin (n+r)) (Fin n) F) (J J0:Matrix (Fin n) (Fin n) F)
    (D E:Matrix (Fin (n+r)) (Fin (n+r)) F) (hd:D*E=E*D)
    (h:U*V*J=1) (hJ:J0*front U=1)
    (row col:Fin (r+r+1)→Fin n) :
    Matrix.det (((U*D*V)*J*(U*E*V)-(U*E*V)*J*(U*D*V)).submatrix row col)=0 := by
  rw [commutator_two_factors U V J J0 D E hd h hJ]
  exact two_rect_minor_zero _ _ _ _ row col

#print axioms complement_kernel
#print axioms commutator_complement
#print axioms split_kernel
#print axioms top_kernel
#print axioms exact_kernel_factor
#print axioms commutator_two_factors
#print axioms two_rect_minor_zero
#print axioms strassen_minor_zero
end ATG.C3123
