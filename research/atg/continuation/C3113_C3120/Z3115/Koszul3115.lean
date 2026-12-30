import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
namespace ATG.C3115
open scoped BigOperators
variable {R : Type*} [CommRing R] {n k : ℕ}
-- Signed exterior multiplication by a on basis vector t. Over char 2
-- the minus becomes plus. Using all ordered pairs is harmless; the
-- native packet restricts to i<j. No char≠2 or algebraic closure assumption.
def wedge (a : Fin (n+1) → R) (i j t : Fin (n+1)) : R :=
  (if j=t then a i else 0) - (if i=t then a j else 0)

theorem wedge_kernel (a : Fin (n+1) → R) (i j : Fin (n+1)) :
    ∑ t, wedge a i j t * a t = 0 := by
  simp only [wedge,sub_mul,Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq',Finset.mul_sum,mul_comm]

-- This is the exact sum of the two signed coordinate entries of K(CP).
variable {b c : Type*}
def cpTensor (a : Fin (n+1) → Fin k → R) (B : b → Fin k → R)
    (C : c → Fin k → R) (i : Fin (n+1)) (j:b) (h:c) : R :=
  ∑ l, a i l * B j l * C h l

def koszul (T : Fin (n+1) → b → c → R)
    (i j t : Fin (n+1)) (z:b) (h:c) : R :=
  (if j=t then T i z h else 0) - (if i=t then T j z h else 0)

theorem koszul_cp (a : Fin (n+1) → Fin k → R) (B : b → Fin k → R)
    (C : c → Fin k → R) (i j t : Fin (n+1)) (z:b) (h:c) :
    koszul (cpTensor a B C) i j t z h =
      ∑ l, wedge (fun v => a v l) i j t * B z l * C h l := by
  by_cases hij:j=t <;> by_cases hit:i=t
  all_goals simp [koszul,wedge,cpTensor,hij,hit,sub_mul,Finset.sum_sub_distrib]

-- Exact original coordinate placeholders Y=T−CP.
theorem koszul_subst (T U : Fin (n+1) → b → c → R)
    (i j t:Fin (n+1)) (z:b) (h:c) :
    koszul U i j t z h + koszul (fun i j h=>T i j h-U i j h) i j t z h =
      koszul T i j t z h := by
  unfold koszul
  by_cases hj:j=t <;> by_cases hi:i=t <;> simp [hj,hi] <;> ring

section Patch
variable {F : Type*} [Field F]
-- Last-coordinate patch for generic CP factors over the fraction
-- field: each factor's last variable is nonzero. The resulting
-- denominator is in a proof of determinant zero only, not IPS gates.
def coeff (a : Fin (n+1) → F) (e : Fin n) (t : Fin (n+1)) : F :=
  Fin.lastCases (-(a e.castSucc / a (Fin.last n)))
    (fun v => if e=v then 1 else 0) t

theorem wedge_patch (a : Fin (n+1) → F) (ha:a (Fin.last n)≠0)
    (i j t : Fin (n+1)) :
    wedge a i j t = ∑ e : Fin n, wedge a i j e.castSucc * coeff a e t := by
  refine Fin.lastCases ?_ (fun q => ?_) t
  · have h:=wedge_kernel a i j
    rw [Fin.sum_univ_castSucc] at h
    have hl : wedge a i j (Fin.last n) * a (Fin.last n) =
        -(∑ e : Fin n, wedge a i j e.castSucc * a e.castSucc) := by
      exact eq_neg_of_add_eq_zero_right h
    simp only [coeff,Fin.lastCases_last,mul_neg,Finset.sum_neg_distrib,div_eq_mul_inv,←mul_assoc,←Finset.sum_mul]
    rw [←neg_mul,←div_eq_mul_inv]
    exact (eq_div_iff ha).2 hl
  · simp [coeff,Fin.lastCases_castSucc,Finset.sum_ite_eq']

-- Exact selected minor matrix on the generic nonzero-coordinate
-- patch, with inner factor index Fin k × Fin n of cardinal k*n.
variable {b' c' : Type*} {s : ℕ}
def Kminor (a : Fin (n+1) → Fin k → F) (B:b'→Fin k→F) (C:c'→Fin k→F)
    (row:Fin s→Fin (n+1)×Fin (n+1)×c') (col:Fin s→Fin (n+1)×b') :
    Matrix (Fin s) (Fin s) F :=
  fun i j => koszul (cpTensor a B C) (row i).1 (row i).2.1 (col j).1 (col j).2 (row i).2.2

def Kleft (a : Fin (n+1) → Fin k → F) (C:c'→Fin k→F)
    (row:Fin s→Fin (n+1)×Fin (n+1)×c') :
    Matrix (Fin s) (Fin k × Fin n) F :=
  fun i le => wedge (fun v=>a v le.1) (row i).1 (row i).2.1 le.2.castSucc * C (row i).2.2 le.1

def Kright (a : Fin (n+1) → Fin k → F) (B:b'→Fin k→F)
    (col:Fin s→Fin (n+1)×b') :
    Matrix (Fin k × Fin n) (Fin s) F :=
  fun le j => coeff (fun v=>a v le.1) le.2 (col j).1 * B (col j).2 le.1

theorem koszul_factor_patch (a : Fin (n+1) → Fin k → F) (B:b'→Fin k→F) (C:c'→Fin k→F)
    (ha:∀l,a (Fin.last n) l≠0)
    (row:Fin s→Fin (n+1)×Fin (n+1)×c') (col:Fin s→Fin (n+1)×b') :
    Kminor a B C row col = Kleft a C row * Kright a B col := by
  ext i j
  simp only [Kminor,Matrix.mul_apply,Kleft,Kright]
  rw [koszul_cp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  rw [wedge_patch _ (ha l)]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem koszul_minor_det_zero (a : Fin (n+1) → Fin k → F) (B:b'→Fin k→F) (C:c'→Fin k→F)
    (ha:∀l,a (Fin.last n) l≠0)
    (row:Fin (k*n+1)→Fin (n+1)×Fin (n+1)×c') (col:Fin (k*n+1)→Fin (n+1)×b') :
    Matrix.det (Kminor a B C row col)=0 := by
  let e : Fin (k*n) ≃ Fin k × Fin n := Fintype.equivOfCardEq (by simp)
  let L : Matrix (Fin (k*n+1)) (Fin (k*n)) F := fun i j=>Kleft a C row i (e j)
  let Q : Matrix (Fin (k*n)) (Fin (k*n+1)) F := fun i j=>Kright a B col (e i) j
  have h : L*Q=Kminor a B C row col := by
    rw [koszul_factor_patch a B C ha]
    ext i j
    simp only [Matrix.mul_apply,L,Q]
    exact Fintype.sum_equiv e _ _ (fun _=>rfl)
  let LP : Matrix (Fin (k*n+1)) (Fin (k*n+1)) F :=
    fun i j=>Fin.lastCases 0 (fun t=>L i t) j
  let QP : Matrix (Fin (k*n+1)) (Fin (k*n+1)) F :=
    fun i j=>Fin.lastCases 0 (fun t=>Q t j) i
  have hp : LP*QP=L*Q := by
    ext i j; simp [LP,QP,Matrix.mul_apply,Fin.sum_univ_castSucc]
  have hz : Matrix.det LP=0 := Matrix.det_eq_zero_of_column_eq_zero (Fin.last (k*n)) (fun i=>by simp [LP])
  rw [←h,←hp,Matrix.det_mul,hz,zero_mul]

end Patch
#print axioms wedge_kernel
#print axioms koszul_cp
#print axioms koszul_subst
#print axioms wedge_patch
#print axioms koszul_factor_patch
#print axioms koszul_minor_det_zero
end ATG.C3115
