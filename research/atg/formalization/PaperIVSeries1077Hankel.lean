import PaperIVSeries1077
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.Card

/-! E945 exact finite selected Hankel factorization and genuine obstruction
to an inverse. The agreement hypothesis is the local finite horizon, not
an assumed infinite rank statement or a model-theoretic assertion. -/
namespace ATG.PaperIVSeries1077

open Matrix

/-- Actual stationary unary matrix representation. -/
noncomputable def stationary {F : Type*} [Semiring F] {d : Nat}
    (u : Matrix (Fin 1) (Fin d) F) (M : Matrix (Fin d) (Fin d) F)
    (v : Matrix (Fin d) (Fin 1) F) (n : Nat) : F :=
  (u*M^n*v) 0 0

/-- Rows are actual prefix contractions, columns actual suffix contractions. -/
noncomputable def leftFactors {F : Type*} [Semiring F] {d k : Nat}
    (u : Matrix (Fin 1) (Fin d) F) (M : Matrix (Fin d) (Fin d) F)
    (r : Fin k → Nat) : Matrix (Fin k) (Fin d) F :=
  fun i t => (u*M^(r i)) 0 t

noncomputable def rightFactors {F : Type*} [Semiring F] {d k : Nat}
    (M : Matrix (Fin d) (Fin d) F) (v : Matrix (Fin d) (Fin 1) F)
    (c : Fin k → Nat) : Matrix (Fin d) (Fin k) F :=
  fun t j => (M^(c j)*v) t 0

theorem selected_hankel_factor_exact {F : Type*} [Semiring F] {d k : Nat}
    (u : Matrix (Fin 1) (Fin d) F) (M : Matrix (Fin d) (Fin d) F)
    (v : Matrix (Fin d) (Fin 1) F) (r c : Fin k → Nat)
    (s : Nat → F)
    (h : ∀ i j, s (r i+c j) = stationary u M v (r i+c j)) :
    (Matrix.of fun i j => s (r i+c j) : Matrix (Fin k) (Fin k) F) =
      leftFactors u M r * rightFactors M v c := by
  ext i j
  change s (r i+c j) = _
  rw [h i j]
  unfold stationary
  rw [pow_add,← Matrix.mul_assoc,Matrix.mul_assoc (u*M^(r i)),Matrix.mul_apply]
  rfl

/-- No genuine left inverse of a (d+1)-square factor through d coordinates
over the fixed field F₂. Finiteness/cardinality proves the dimension
obstruction without importing a rank function or assumed inverse theorem. -/
theorem thin_factor_no_left_inverse (d : Nat)
    (P : Matrix (Fin (d+1)) (Fin d) F₂)
    (Q : Matrix (Fin d) (Fin (d+1)) F₂)
    (K : Matrix (Fin (d+1)) (Fin (d+1)) F₂) :
    K*(P*Q) ≠ 1 := by
  intro h
  have hinj : Function.Injective (Matrix.toLin' Q) := by
    intro x y he
    have he' := congrArg (fun z => Matrix.toLin' (K*P) z) he
    simp only [← Matrix.toLin'_mul_apply, Matrix.mul_assoc, h, Matrix.toLin'_one,
      LinearMap.id_apply] at he'
    exact he'
  have hc := Fintype.card_le_of_injective (Matrix.toLin' Q) hinj
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card] at hc
  rw [pow_succ] at hc
  have hpos : 0 < 2^d := Nat.pow_pos (by decide)
  omega

/-- Genuine selected Hankel minor from any matching finite horizon cannot
carry a left inverse when it has d+1 rows and columns. -/
theorem selected_hankel_no_left_inverse {d : Nat}
    (u : Matrix (Fin 1) (Fin d) F₂) (M : Matrix (Fin d) (Fin d) F₂)
    (v : Matrix (Fin d) (Fin 1) F₂) (r c : Fin (d+1) → Nat)
    (s : Nat → F₂)
    (h : ∀ i j, s (r i+c j) = stationary u M v (r i+c j))
    (K : Matrix (Fin (d+1)) (Fin (d+1)) F₂) :
    K*(Matrix.of fun i j => s (r i+c j) : Matrix (Fin (d+1)) (Fin (d+1)) F₂) ≠ 1 := by
  rw [selected_hankel_factor_exact u M v r c s h]
  exact thin_factor_no_left_inverse d _ _ K

end ATG.PaperIVSeries1077
