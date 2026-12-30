import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
namespace ATG.C3099
open scoped BigOperators
variable {R : Type*} [CommRing R] {k : ℕ}

-- Pad the rectangular factors with one zero column / row, over any
-- commutative ring, not just Boolean points or a field.
def padCol (A : Matrix (Fin (k+1)) (Fin k) R) :
    Matrix (Fin (k+1)) (Fin (k+1)) R :=
  fun i j => Fin.lastCases 0 (fun t => A i t) j

def padRow (B : Matrix (Fin k) (Fin (k+1)) R) :
    Matrix (Fin (k+1)) (Fin (k+1)) R :=
  fun i j => Fin.lastCases 0 (fun t => B t j) i

theorem pad_mul (A : Matrix (Fin (k+1)) (Fin k) R)
    (B : Matrix (Fin k) (Fin (k+1)) R) :
    padCol A * padRow B = A * B := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_castSucc, padCol, padRow]

theorem rect_det_zero (A : Matrix (Fin (k+1)) (Fin k) R)
    (B : Matrix (Fin k) (Fin (k+1)) R) :
    Matrix.det (A*B)=0 := by
  have hz : Matrix.det (padCol A)=0 :=
    Matrix.det_eq_zero_of_column_eq_zero (Fin.last k) (fun i => by simp [padCol])
  rw [← pad_mul A B,Matrix.det_mul,hz,zero_mul]

def cert (A : Matrix (Fin (k+1)) (Fin k) R)
    (B : Matrix (Fin k) (Fin (k+1)) R)
    (Y : Matrix (Fin (k+1)) (Fin (k+1)) R) : R :=
  Matrix.det (A*B+Y)-Matrix.det (A*B)

theorem cert_zero (A : Matrix (Fin (k+1)) (Fin k) R)
    (B : Matrix (Fin k) (Fin (k+1)) R) :
    cert A B 0=0 := by simp [cert]

theorem cert_minor (A : Matrix (Fin (k+1)) (Fin k) R)
    (B : Matrix (Fin k) (Fin (k+1)) R) :
    cert A B (1-A*B)=1 := by
  unfold cert
  rw [rect_det_zero A B,sub_zero,add_sub_cancel,Matrix.det_one]

#print axioms pad_mul
#print axioms rect_det_zero
#print axioms cert_zero
#print axioms cert_minor
end ATG.C3099
