import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
namespace ATG.Near3155
open Matrix
variable {K : Type*} [Field K]

def core (a b u v w : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1,0,a; 0,1,b; u,v,w]
def residual (a b u v w : K) := w-u*a-v*b

theorem core_det (a b u v w : K) : (core a b u v w).det = residual a b u v w := by
  simp [core, residual, Matrix.det_fin_three]
  ring

theorem core_near (a b u v w : K) :
    ∀ i j : Fin 3, core a b u v w i j =
      (![1,0,u] : Fin 3 → K) i * (![1,0,a] : Fin 3 → K) j +
      (![0,1,v] : Fin 3 → K) i * (![0,1,b] : Fin 3 → K) j +
      (![0,0,residual a b u v w] : Fin 3 → K) i * (![0,0,1] : Fin 3 → K) j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [core,residual] <;> ring

theorem core_good (a b u v w : K) (h : residual a b u v w = 0) :
    ∀ i j : Fin 3, core a b u v w i j =
      (![1,0,u] : Fin 3 → K) i * (![1,0,a] : Fin 3 → K) j +
      (![0,1,v] : Fin 3 → K) i * (![0,1,b] : Fin 3 → K) j := by
  intro i j
  rw [core_near a b u v w i j,h]
  have hz : (![0,0,(0:K)] : Fin 3 → K) i = 0 := by fin_cases i <;> rfl
  rw [hz,zero_mul,add_zero]

-- Whole direct-sum correction: one exceptional block yields a single
-- extra rank-one matrix with support only at that block's third pivot.
theorem all_blocks_one_error {B : Type*} [DecidableEq B]
    (a b u v w : B → K) (bad : B)
    (h : ∀ l, l ≠ bad → residual (a l) (b l) (u l) (v l) (w l) = 0)
    (l : B) (i j : Fin 3) :
    core (a l) (b l) (u l) (v l) (w l) i j =
      (![1,0,u l] : Fin 3 → K) i * (![1,0,a l] : Fin 3 → K) j +
      (![0,1,v l] : Fin 3 → K) i * (![0,1,b l] : Fin 3 → K) j +
      (if l = bad ∧ i = 2 ∧ j = 2 then residual (a bad) (b bad) (u bad) (v bad) (w bad) else 0) := by
  by_cases hl : l = bad
  · subst l
    rw [core_near]
    fin_cases i <;> fin_cases j <;> simp
  · rw [core_good _ _ _ _ _ (h l hl)]
    simp [hl]

-- Selector DAG evaluated at the binary zero: all gate definitions
-- hold and exactly the output comparison h=0 fails, over every field.
def sel (t : K) := (t*t+t+1)*(t*t*t+t+1)
theorem sel_zero : sel (0:K) = 1 := by simp [sel]
theorem sel_zero_nonroot : sel (0:K) ≠ 0 := by rw [sel_zero];exact one_ne_zero

theorem sel_roots (t : K) : sel t = 0 ↔ t*t+t+1=0 ∨ t*t*t+t+1=0 := by
  exact mul_eq_zero
#print axioms core_det
#print axioms core_near
#print axioms core_good
#print axioms all_blocks_one_error
#print axioms sel_zero
#print axioms sel_zero_nonroot
#print axioms sel_roots
end ATG.Near3155
