import ActualMatrix1108

namespace RankFollowup.Incidence
open Lean.Grind RankFollowup.ActualMatrix
universe u v
variable {R : Type u} [CommSemiring R]
variable {I J : Type v}

noncomputable def incidence (f : I → J) : Mat I J R := by
  classical
  exact fun i j => if f i = j then 1 else 0

def transpose (A : Mat I J R) : Mat J I R :=
  fun j i => A i j

theorem sumOn_congr (xs : List J) (f g : J → R)
    (h : ∀ j, f j = g j) : sumOn xs f = sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + sumOn xs f = g x + sumOn xs g
    rw [h, ih]

theorem sumOn_zero (xs : List J) :
    sumOn xs (fun _ => (0 : R)) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 0 + sumOn xs (fun _ => (0 : R)) = 0
    rw [ih, Semiring.add_zero]

theorem incidence_right_inverse (js : List J) (f : I → J)
    (hf : Function.Injective f) (hn : js.Nodup) (hall : ∀ j, j ∈ js) :
    matMul js (incidence (R := R) f) (transpose (incidence f)) = eye I := by
  classical
  funext i k
  unfold matMul transpose
  by_cases h : i = k
  · subst k
    have hh : (fun j => incidence (R := R) f i j * incidence f i j) =
        (fun j => if f i = j then (1 : R) else 0) := by
      funext j
      by_cases he : f i = j <;>
        simp [incidence, he, Semiring.mul_one, Semiring.zero_mul, Semiring.mul_zero]
    rw [hh, sumOn_select js (f i) (fun _ => (1 : R)) hn (hall (f i))]
    simp [eye]
  · have hneq : f i ≠ f k := fun he => h (hf he)
    have hh : (fun j => incidence (R := R) f i j * incidence f k j) =
        (fun _ => (0 : R)) := by
      funext j
      by_cases h1 : f i = j
      · have h2 : f k ≠ j := fun h2 => hneq (h1.trans h2.symm)
        simp [incidence, h1, h2, Semiring.mul_zero]
      · simp [incidence, h1, Semiring.zero_mul]
    rw [hh, sumOn_zero]
    simp [eye, h]

def prodOn (f : I → R) : List I → R
  | [] => 1
  | i :: is => f i * prodOn f is

theorem prodIncidence (f : I → J) (xs : List I) (j : J) :
    prodOn (fun i => incidence (R := R) f i j) xs =
      @ite R (∀ i, i ∈ xs → f i = j) (Classical.propDecidable _) 1 0 := by
  classical
  induction xs with
  | nil => simp [prodOn]
  | cons x xs ih =>
    simp only [prodOn, ih]
    by_cases h1 : f x = j <;> by_cases h2 : ∀ i, i ∈ xs → f i = j <;>
      simp [incidence, List.mem_cons, h1, h2, Semiring.one_mul, Semiring.zero_mul, Semiring.mul_zero]

theorem diagonal_tensor_incidence (js : List J) (f : I → J)
    (hf : Function.Injective f) (hn : js.Nodup) (hall : ∀ j, j ∈ js)
    (h : I) (rest : List I) :
    sumOn js (fun j => prodOn (fun i => incidence (R := R) f i j) (h::rest)) =
      @ite R (∀ i, i ∈ rest → i = h) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases hallEq : ∀ i, i ∈ rest → i = h
  · have hh : (fun j => prodOn (fun i => incidence (R := R) f i j) (h::rest)) =
        (fun j => if f h = j then (1 : R) else 0) := by
      funext j
      rw [prodIncidence]
      have he : (∀ i, i ∈ h::rest → f i = j) ↔ f h = j := by
        constructor
        · intro H
          exact H h (by simp)
        · intro hj i hi
          rcases List.mem_cons.mp hi with hi | hi
          · subst i; exact hj
          · rw [hallEq i hi]; exact hj
      simp only [he]
    rw [hh, sumOn_select js (f h) (fun _ => (1 : R)) hn (hall (f h)), if_pos hallEq]
  · have hh : (fun j => prodOn (fun i => incidence (R := R) f i j) (h::rest)) =
        (fun _ => (0 : R)) := by
      funext j
      rw [prodIncidence]
      have he : ¬(∀ i, i ∈ h::rest → f i = j) := by
        intro H
        apply hallEq
        intro i hi
        apply hf
        exact (H i (List.mem_cons.mpr (.inr hi))).trans (H h (by simp)).symm
      rw [if_neg he]
    rw [hh, sumOn_zero, if_neg hallEq]

theorem missing_column_reverse {I : Type v} (is : List I) (f : I → I)
    (hf : Function.Injective f) (hn : is.Nodup) (hall : ∀ i, i ∈ is)
    (b : I) (hmiss : ∀ i, f i ≠ b) (hne : (0 : R) ≠ 1) :
    let V := incidence (R := R) f
    let U := transpose V
    matMul is V U = eye I ∧ matMul is U V ≠ eye I := by
  dsimp only
  refine ⟨incidence_right_inverse is f hf hn hall, ?_⟩
  intro H
  have hb := congrFun (congrFun H b) b
  have hz : (fun i => transpose (incidence (R := R) f) b i * incidence f i b) =
      (fun _ => (0 : R)) := by
    classical
    funext i
    simp [transpose, incidence, hmiss i, Semiring.zero_mul]
  change sumOn is (fun i => transpose (incidence (R := R) f) b i * incidence f i b) = eye I b b at hb
  rw [hz, sumOn_zero] at hb
  have h1 : eye (R := R) I b b = 1 := by
    classical
    simp [eye]
  rw [h1] at hb
  exact hne hb

#print axioms missing_column_reverse
#print axioms incidence_right_inverse
#print axioms prodIncidence
#print axioms diagonal_tensor_incidence
end RankFollowup.Incidence
