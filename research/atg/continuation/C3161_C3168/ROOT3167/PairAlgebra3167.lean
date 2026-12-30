import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
namespace ATG.PairAlgebra3167
open Matrix
open scoped BigOperators
section
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Exact adjoint relation on all diagonal coordinate projectors: its
    two matrices are equal diagonal matrices. -/
theorem projector_pair (A B : Matrix I I K)
    (h : ∀ l, A * Matrix.diagonal (fun i => if i=l then 1 else 0) =
      Matrix.diagonal (fun i => if i=l then 1 else 0) * B) :
    ∃ d : I→K, A=Matrix.diagonal d ∧ B=Matrix.diagonal d := by
  refine ⟨fun i=>A i i, ?_, ?_⟩
  · ext i j
    have he := congrFun (congrFun (h j) i) j
    by_cases hj:i=j
    · subst j; simp
    · simpa [Matrix.mul_diagonal,Matrix.diagonal_mul,hj,Matrix.diagonal_apply] using he
  · ext i j
    have he := congrFun (congrFun (h i) i) j
    by_cases hj:i=j
    · subst j; simpa [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diagonal_apply] using he.symm
    · simpa [Matrix.mul_diagonal,Matrix.diagonal_mul,hj,Ne.symm hj,Matrix.diagonal_apply] using he.symm

/-- Equal diagonal matrices satisfy every coordinate-projector relation. -/
theorem diagonal_pair (d : I→K) (l:I) :
    Matrix.diagonal d * Matrix.diagonal (fun i => if i=l then 1 else 0) =
      Matrix.diagonal (fun i => if i=l then 1 else 0) * Matrix.diagonal d := by
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

/-- Change of invertible bases transports the adjoint relation exactly. -/
theorem normalized_pair (A B U Ui V Vi E : Matrix I I K)
    (hu : Ui*U=1)(hu' : U*Ui=1)(hv : V*Vi=1)(hv' : Vi*V=1) :
    A*(U*E*V)=(U*E*V)*B ↔
      (Ui*A*U)*E=E*(V*B*Vi) := by
  constructor
  · intro h
    calc
      (Ui*A*U)*E = ((Ui*A*U)*E)*(V*Vi) := by rw [hv, mul_one]
      _ = Ui*(A*(U*E*V))*Vi := by simp only [Matrix.mul_assoc]
      _ = Ui*((U*E*V)*B)*Vi := by rw [h]
      _ = (Ui*U)*E*(V*B*Vi) := by simp only [Matrix.mul_assoc]
      _ = E*(V*B*Vi) := by rw [hu,one_mul]
  · intro h
    calc
      A*(U*E*V) = (U*Ui)*(A*(U*E*V)) := by rw [hu',one_mul]
      _ = U*((Ui*A*U)*E)*V := by simp only [Matrix.mul_assoc]
      _ = U*(E*(V*B*Vi))*V := by rw [h]
      _ = ((U*E*V)*B)*(Vi*V) := by simp only [Matrix.mul_assoc]
      _ = (U*E*V)*B := by rw [hv',mul_one]

/-- On simultaneous eigenbases sharing distinct labels, the transformed
    slice has zero off-diagonal entries. This needs only one unequal
    label coordinate for each pair of eigenvectors. -/
theorem unequal_labels_kill {L : Type*} (C : Matrix I I K)
    (labels : L→I→K) (h : ∀ l, Matrix.diagonal (labels l)*C=C*Matrix.diagonal (labels l))
    (hsep : ∀ i j, i≠j → ∃ l, labels l i ≠ labels l j) (i j:I) (hij:i≠j) :
    C i j=0 := by
  obtain ⟨l,hl⟩:=hsep i j hij
  have h' := congrFun (congrFun (h l) i) j
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at h'
  have hz : (labels l i-labels l j)*C i j=0 := by
    rw [sub_mul,mul_comm (labels l j)]; exact sub_eq_zero.mpr h'
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hl)
end

/-- In binary diagonal algebra every element is idempotent. -/
theorem binary_diagonal_idempotent {I : Type*}[Fintype I][DecidableEq I]
    (d:I→ZMod 2) : Matrix.diagonal d * Matrix.diagonal d=Matrix.diagonal d := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  have hb : ∀ a : ZMod 2, a*a=a := by decide
  exact hb (d i)
/-- The pair relation is an algebra under componentwise multiplication. -/
theorem pair_mul {R I:Type*}[Semiring R][Fintype I][DecidableEq I]
    (A B C D M : Matrix I I R) (h₁:A*M=M*B)(h₂:C*M=M*D) :
    (A*C)*M=M*(B*D) := by
  rw [Matrix.mul_assoc,h₂,← Matrix.mul_assoc,h₁,Matrix.mul_assoc]

/-- A commuting binary matrix pair has additive square. -/
theorem square_add {I:Type*}[Fintype I][DecidableEq I]
    (A B : Matrix I I (ZMod 2))(h:A*B=B*A) :
    (A+B)*(A+B)=A*A+B*B := by
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,h]
  ext i j
  simp only [Matrix.add_apply]
  have hb : ∀ a b c : ZMod 2, (a+b)+(b+c)=a+c := by decide
  exact hb _ _ _

#print axioms pair_mul
#print axioms square_add
#print axioms projector_pair
#print axioms diagonal_pair
#print axioms normalized_pair
#print axioms unequal_labels_kill
#print axioms binary_diagonal_idempotent
end ATG.PairAlgebra3167
