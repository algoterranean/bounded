import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
namespace ATG.C3107
open scoped BigOperators
variable {R : Type*} [CommRing R] {k : ℕ}
def padCol (A : Matrix (Fin (k+1)) (Fin k) R) :
    Matrix (Fin (k+1)) (Fin (k+1)) R :=
  fun i j => Fin.lastCases 0 (fun t => A i t) j
def padRow (B : Matrix (Fin k) (Fin (k+1)) R) :
    Matrix (Fin (k+1)) (Fin (k+1)) R :=
  fun i j => Fin.lastCases 0 (fun t => B t j) i
theorem rect_det_zero (A : Matrix (Fin (k+1)) (Fin k) R)
    (B : Matrix (Fin k) (Fin (k+1)) R) : Matrix.det (A*B)=0 := by
  have h : padCol A * padRow B = A * B := by
    ext i j; simp [Matrix.mul_apply,Fin.sum_univ_castSucc,padCol,padRow]
  have hz : Matrix.det (padCol A)=0 :=
    Matrix.det_eq_zero_of_column_eq_zero (Fin.last k) (fun i => by simp [padCol])
  rw [←h,Matrix.det_mul,hz,zero_mul]
-- Actual normalized identity over arbitrary ring including polynomial ring:
-- u is supplied inverse for the determinant of the constant minor.
def normCert (A : Matrix (Fin (k+1)) (Fin k) R)
    (B : Matrix (Fin k) (Fin (k+1)) R)
    (Y : Matrix (Fin (k+1)) (Fin (k+1)) R) (u:R) : R :=
  u * (Matrix.det (A*B+Y)-Matrix.det (A*B))
theorem normalized_zero (A : Matrix (Fin (k+1)) (Fin k) R)
    (B : Matrix (Fin k) (Fin (k+1)) R) (u:R) :
    normCert A B 0 u = 0 := by simp [normCert]
theorem normalized_one (A : Matrix (Fin (k+1)) (Fin k) R)
    (B : Matrix (Fin k) (Fin (k+1)) R)
    (T : Matrix (Fin (k+1)) (Fin (k+1)) R) (u:R)
    (hu : u*Matrix.det T=1) :
    normCert A B (T-A*B) u = 1 := by
  unfold normCert
  rw [rect_det_zero A B,sub_zero,add_sub_cancel,hu]
-- Exact selected axis-1 minor of a formal order-three product sum.
variable {a b c : Type*}
def cpTensor (U : a → Fin k → R) (V : b → Fin k → R)
    (W : c → Fin k → R) (i:a) (j:b) (h:c) : R :=
  ∑ l, U i l * V j l * W h l
def minor1 (U : a → Fin k → R) (V : b → Fin k → R)
    (W : c → Fin k → R) (rows:Fin (k+1)→a)
    (cols:Fin (k+1)→b×c) : Matrix (Fin (k+1)) (Fin (k+1)) R :=
  fun i j => cpTensor U V W (rows i) (cols j).1 (cols j).2
def rowFactor (U : a → Fin k → R) (rows:Fin (k+1)→a) :
    Matrix (Fin (k+1)) (Fin k) R := fun i l => U (rows i) l
def colFactor (V : b → Fin k → R) (W : c → Fin k → R)
    (cols:Fin (k+1)→b×c) : Matrix (Fin k) (Fin (k+1)) R :=
    fun l j => V (cols j).1 l * W (cols j).2 l
theorem minor1_exact (U : a → Fin k → R) (V : b → Fin k → R)
    (W : c → Fin k → R) (rows:Fin (k+1)→a) (cols:Fin (k+1)→b×c) :
    minor1 U V W rows cols = rowFactor U rows * colFactor V W cols := by
  ext i j
  simp [minor1,cpTensor,Matrix.mul_apply,rowFactor,colFactor,mul_assoc]
theorem minor1_det_zero (U : a → Fin k → R) (V : b → Fin k → R)
    (W : c → Fin k → R) (rows:Fin (k+1)→a) (cols:Fin (k+1)→b×c) :
    Matrix.det (minor1 U V W rows cols)=0 := by
  rw [minor1_exact]
  apply rect_det_zero
#print axioms rect_det_zero
#print axioms normalized_zero
#print axioms normalized_one
#print axioms minor1_exact
#print axioms minor1_det_zero
end ATG.C3107
