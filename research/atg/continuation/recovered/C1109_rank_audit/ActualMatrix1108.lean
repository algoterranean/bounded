import Lean
namespace RankFollowup.ActualMatrix
open Lean.Grind
universe u v
variable {R : Type u} [CommSemiring R]

def sumOn {I : Type v} (xs : List I) (f : I → R) : R :=
  xs.foldr (fun x s => f x + s) 0

theorem sumOn_append {I : Type v} (xs ys : List I) (f : I → R) :
    sumOn (xs ++ ys) f = sumOn xs f + sumOn ys f := by
  induction xs with
  | nil => simp [sumOn]; grind
  | cons x xs ih =>
    change f x + sumOn (xs ++ ys) f = (f x + sumOn xs f) + sumOn ys f
    rw [ih, Semiring.add_assoc]

theorem sumOn_map {I J : Type v} (xs : List I) (g : I → J) (f : J → R) :
    sumOn (xs.map g) f = sumOn xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f (g x) + sumOn (xs.map g) f = f (g x) + sumOn xs (fun x => f (g x))
    rw [ih]

theorem sumOn_mul_left {I : Type v} (xs : List I) (f : I → R) (a : R) :
    sumOn xs (fun x => a * f x) = a * sumOn xs f := by
  induction xs with
  | nil => change 0 = a * 0; rw [Semiring.mul_zero]
  | cons x xs ih =>
    change a * f x + sumOn xs (fun x => a * f x) = a * (f x + sumOn xs f)
    rw [ih, Semiring.left_distrib]

theorem sumOn_mul_right {I : Type v} (xs : List I) (f : I → R) (a : R) :
    sumOn xs (fun x => f x * a) = sumOn xs f * a := by
  induction xs with
  | nil => change 0 = 0 * a; rw [Semiring.zero_mul]
  | cons x xs ih =>
    change f x * a + sumOn xs (fun x => f x * a) = (f x + sumOn xs f) * a
    rw [ih, Semiring.right_distrib]

def pairList {I J : Type v} (xs : List I) (ys : List J) : List (I × J) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem sumOn_pairs {I J : Type v} (xs : List I) (ys : List J) (f : I × J → R) :
    sumOn (pairList xs ys) f =
      sumOn xs (fun x => sumOn ys (fun y => f (x,y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change sumOn ((ys.map (fun y => (x,y))) ++ pairList xs ys) f =
      sumOn ys (fun y => f (x,y)) + sumOn xs (fun x => sumOn ys (fun y => f (x,y)))
    rw [sumOn_append, sumOn_map, ih]

def Mat (I J : Type v) (R : Type u) := I → J → R

def matMul {I J K : Type v} (js : List J) (A : Mat I J R) (B : Mat J K R) : Mat I K R :=
  fun i k => sumOn js (fun j => A i j * B j k)

def kron {I J K L : Type v} (A : Mat I J R) (B : Mat K L R) : Mat (I × K) (J × L) R :=
  fun i j => A i.1 j.1 * B i.2 j.2

theorem kron_interchange {I J K L P Q : Type v}
    (js : List J) (ps : List P)
    (A : Mat I J R) (B : Mat J K R) (C : Mat L P R) (D : Mat P Q R) :
    matMul (pairList js ps) (kron A C) (kron B D) =
      kron (matMul js A B) (matMul ps C D) := by
  funext i k
  unfold matMul kron
  rw [sumOn_pairs]
  have inner (j : J) :
      sumOn ps (fun p => (A i.1 j * C i.2 p) * (B j k.1 * D p k.2)) =
      (A i.1 j * B j k.1) * sumOn ps (fun p => C i.2 p * D p k.2) := by
    have heq : (fun p => (A i.1 j * C i.2 p) * (B j k.1 * D p k.2)) =
        (fun p => (A i.1 j * B j k.1) * (C i.2 p * D p k.2)) := by
      funext p
      grind
    rw [heq, sumOn_mul_left]
  rw [show (fun j => sumOn ps (fun p => (A i.1 j * C i.2 p) * (B j k.1 * D p k.2))) =
      (fun j => (A i.1 j * B j k.1) * sumOn ps (fun p => C i.2 p * D p k.2))
      from funext inner, sumOn_mul_right]

noncomputable def eye (I : Type v) : Mat I I R := by
  classical
  exact fun i j => if i = j then 1 else 0

theorem kron_eye (I J : Type v) :
    kron (eye (R := R) I) (eye (R := R) J) = eye (R := R) (I × J) := by
  classical
  funext i j
  rcases i with ⟨i₁,i₂⟩
  rcases j with ⟨j₁,j₂⟩
  by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;>
    simp [kron, eye, h₁, h₂, Semiring.mul_one, Semiring.zero_mul, Semiring.mul_zero]

def powIndex (I : Type v) : Nat → Type v
  | 0 => I
  | k+1 => I × powIndex I k

def powList {I : Type v} (xs : List I) : (k : Nat) → List (powIndex I k)
  | 0 => xs
  | k+1 => pairList xs (powList xs k)

def matPower {I J : Type v} (A : Mat I J R) : (k : Nat) →
    Mat (powIndex I k) (powIndex J k) R
  | 0 => A
  | k+1 => kron A (matPower A k)

theorem matPower_split {I J : Type v} (js : List J)
    (A : Mat I J R) (B : Mat J I R) (hAB : matMul js A B = eye I) (k : Nat) :
    matMul (powList js k) (matPower A k) (matPower B k) = eye (powIndex I k) := by
  induction k with
  | zero => exact hAB
  | succ k ih =>
    change matMul (pairList js (powList js k))
      (kron A (matPower A k)) (kron B (matPower B k)) =
      eye (I × powIndex I k)
    rw [kron_interchange, hAB, ih, kron_eye]

theorem sumOn_add {I : Type v} (xs : List I) (f g : I → R) :
    sumOn xs (fun x => f x + g x) = sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => simp [sumOn, Semiring.add_zero]
  | cons x xs ih =>
    change f x + g x + sumOn xs (fun x => f x + g x) =
      (f x + sumOn xs f) + (g x + sumOn xs g)
    rw [ih]
    grind

theorem sumOn_swap {I J : Type v} (xs : List I) (ys : List J) (f : I → J → R) :
    sumOn xs (fun x => sumOn ys (f x)) =
      sumOn ys (fun y => sumOn xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = sumOn ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      change 0 = 0 + sumOn ys (fun _ => 0)
      rw [← ih, Semiring.add_zero]
  | cons x xs ih =>
    change sumOn ys (f x) + sumOn xs (fun x => sumOn ys (f x)) =
      sumOn ys (fun y => f x y + sumOn xs (fun x => f x y))
    rw [ih, sumOn_add]

theorem matMul_assoc {I J K L : Type v} (js : List J) (ks : List K)
    (A : Mat I J R) (B : Mat J K R) (C : Mat K L R) :
    matMul ks (matMul js A B) C = matMul js A (matMul ks B C) := by
  funext i l
  unfold matMul
  have hl (k : K) : sumOn js (fun j => A i j * B j k) * C k l =
    sumOn js (fun j => (A i j * B j k) * C k l) := (sumOn_mul_right js _ _).symm
  have hr (j : J) : A i j * sumOn ks (fun k => B j k * C k l) =
    sumOn ks (fun k => A i j * (B j k * C k l)) := (sumOn_mul_left ks _ _).symm
  rw [funext hl, funext hr, sumOn_swap]
  congr 1
  funext j
  congr 1
  funext k
  exact Semiring.mul_assoc _ _ _

attribute [local instance] Classical.propDecidable

theorem sumOn_not_mem {I : Type v} (xs : List I) (i : I) (f : I → R)
    (h : i ∉ xs) :
    sumOn xs (fun j => if i = j then f j else 0) = 0 := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : i ≠ x := fun e => h (List.mem_cons.mpr (.inl e))
    have ht : i ∉ xs := fun hm => h (List.mem_cons.mpr (.inr hm))
    change (if i = x then f x else 0) + sumOn xs (fun j => if i = j then f j else 0) = 0
    rw [if_neg hx, ih ht, Semiring.add_zero]

theorem sumOn_select {I : Type v} (xs : List I) (i : I) (f : I → R)
    (hn : xs.Nodup) (hm : i ∈ xs) :
    sumOn xs (fun j => if i = j then f j else 0) = f i := by
  classical
  induction xs with
  | nil => simp at hm
  | cons x xs ih =>
    have hnx := List.nodup_cons.mp hn
    change (if i = x then f x else 0) + sumOn xs (fun j => if i = j then f j else 0) = f i
    by_cases hix : i = x
    · subst i
      rw [if_pos rfl, sumOn_not_mem xs x f hnx.1, Semiring.add_zero]
    · have hmt : i ∈ xs := (List.mem_cons.mp hm).resolve_left hix
      rw [if_neg hix, ih hnx.2 hmt]
      grind

theorem eye_mul {I J : Type v} (is : List I) (A : Mat I J R)
    (hn : is.Nodup) (hAll : ∀ i, i ∈ is) :
    matMul is (eye I) A = A := by
  classical
  funext i j
  unfold matMul eye
  have hl : (fun k => (if i = k then (1 : R) else 0) * A k j) =
      (fun k => if i = k then A k j else 0) := by
    funext k
    split <;> rename_i h <;> simp [h, Semiring.one_mul, Semiring.zero_mul]
  rw [hl, sumOn_select is i (fun k => A k j) hn (hAll i)]

theorem mul_eye {I J : Type v} (js : List J) (A : Mat I J R)
    (hn : js.Nodup) (hAll : ∀ j, j ∈ js) :
    matMul js A (eye J) = A := by
  classical
  funext i j
  unfold matMul eye
  have hl : (fun k => A i k * (if k = j then (1 : R) else 0)) =
      (fun k => if j = k then A i k else 0) := by
    funext k
    by_cases h : j = k
    · subst k
      simp [Semiring.mul_one]
    · have h' : k ≠ j := Ne.symm h
      simp [h,h',Semiring.mul_zero]
  rw [hl, sumOn_select js j (fun k => A i k) hn (hAll j)]

section MatrixDefect
variable {F : Type u} [CommRing F]
def matSub {I J : Type v} (A B : Mat I J F) : Mat I J F := fun i j => A i j - B i j
def matZero (I J : Type v) : Mat I J F := fun _ _ => 0

theorem sumOn_sub {I : Type v} (xs : List I) (f g : I → F) :
    sumOn xs (fun j => f j - g j) = sumOn xs f - sumOn xs g := by
  induction xs with
  | nil => change 0 = (0:F)-0; grind
  | cons x xs ih =>
    change f x - g x + sumOn xs (fun j => f j - g j) =
      (f x + sumOn xs f) - (g x + sumOn xs g)
    rw [ih]
    grind

theorem matMul_sub_left {I J K : Type v} (js : List J)
    (A B : Mat I J F) (C : Mat J K F) :
    matMul js (matSub A B) C = matSub (matMul js A C) (matMul js B C) := by
  funext i k
  unfold matMul matSub
  have h : (fun j => (A i j - B i j) * C j k) =
      (fun j => A i j * C j k - B i j * C j k) := by funext j; grind
  rw [h, sumOn_sub]

theorem matMul_sub_right {I J K : Type v} (js : List J)
    (A : Mat I J F) (B C : Mat J K F) :
    matMul js A (matSub B C) = matSub (matMul js A B) (matMul js A C) := by
  funext i k
  unfold matMul matSub
  have h : (fun j => A i j * (B j k - C j k)) =
      (fun j => A i j * B j k - A i j * C j k) := by funext j; grind
  rw [h, sumOn_sub]

theorem matSub_self {I J : Type v} (A : Mat I J F) :
    matSub A A = matZero I J := by
  funext i j
  unfold matSub matZero
  grind

theorem matSub_zero {I J : Type v} (A : Mat I J F) :
    matSub A (matZero I J) = A := by
  funext i j
  unfold matSub matZero
  grind

theorem matZero_mul {I J K : Type v} (js : List J) (A : Mat J K F) :
    matMul js (matZero I J) A = matZero I K := by
  funext i k
  unfold matMul matZero
  have h : (fun j => (0:F) * A j k) = fun _ => 0 := by funext j; apply Semiring.zero_mul
  rw [h]
  induction js with
  | nil => rfl
  | cons j js ih =>
    change (0:F) + sumOn js (fun _ => 0) = 0
    rw [ih, Semiring.add_zero]

noncomputable def actualDefect {I : Type v} (is : List I) (A B : Mat I I F) : Mat I I F :=
  matSub (eye I) (matMul is B A)

theorem actualDefect_left {I : Type v} (is : List I) (A B : Mat I I F)
    (hn : is.Nodup) (ha : ∀ i, i ∈ is) (hAB : matMul is A B = eye I) :
    matMul is A (actualDefect is A B) = matZero I I := by
  unfold actualDefect
  rw [matMul_sub_right, mul_eye is A hn ha, ← matMul_assoc, hAB, eye_mul is A hn ha, matSub_self]

theorem actualDefect_right {I : Type v} (is : List I) (A B : Mat I I F)
    (hn : is.Nodup) (ha : ∀ i, i ∈ is) (hAB : matMul is A B = eye I) :
    matMul is (actualDefect is A B) B = matZero I I := by
  unfold actualDefect
  rw [matMul_sub_left, eye_mul is B hn ha, matMul_assoc, hAB, mul_eye is B hn ha, matSub_self]

theorem actualDefect_idem {I : Type v} (is : List I) (A B : Mat I I F)
    (hn : is.Nodup) (ha : ∀ i, i ∈ is) (hAB : matMul is A B = eye I) :
    matMul is (actualDefect is A B) (actualDefect is A B) = actualDefect is A B := by
  let E := actualDefect is A B
  change matMul is E (matSub (eye I) (matMul is B A)) = E
  rw [matMul_sub_right, mul_eye is E hn ha, ← matMul_assoc,
    show matMul is E B = matZero I I from actualDefect_right is A B hn ha hAB,
    matZero_mul, matSub_zero]

theorem one_defect_augmentation {I : Type v}
    (is : List I) (A B : Mat I I F) (i j : I) (c : F)
    (hn : is.Nodup) (ha : ∀ k, k ∈ is)
    (hAB : matMul is A B = eye I)
    (hc : c * actualDefect is A B i j = 1) :
    let E := actualDefect is A B
    let S : Mat I (PUnit.{v+1}) F := fun k _ => E k j
    let T : Mat (PUnit.{v+1}) I F := fun _ k => c * E i k
    matMul is A S = matZero I (PUnit.{v+1}) ∧
    matMul is T B = matZero (PUnit.{v+1}) I ∧
    matMul is T S = eye (PUnit.{v+1}) := by
  dsimp only
  let E := actualDefect is A B
  have hAE : matMul is A E = matZero I I := actualDefect_left is A B hn ha hAB
  have hEB : matMul is E B = matZero I I := actualDefect_right is A B hn ha hAB
  have hEE : matMul is E E = E := actualDefect_idem is A B hn ha hAB
  refine ⟨?_, ?_, ?_⟩
  · funext a u
    exact congrFun (congrFun hAE a) j
  · funext u b
    change sumOn is (fun k => (c * E i k) * B k b) = 0
    have h : (fun k => (c * E i k) * B k b) =
        (fun k => c * (E i k * B k b)) := by
      funext k
      exact Semiring.mul_assoc _ _ _
    rw [h, sumOn_mul_left]
    have hentry := congrFun (congrFun hEB i) b
    change sumOn is (fun k => E i k * B k b) = 0 at hentry
    rw [hentry, Semiring.mul_zero]
  · funext u v
    cases u
    cases v
    change sumOn is (fun k => (c * E i k) * E k j) = _
    have h : (fun k => (c * E i k) * E k j) =
        (fun k => c * (E i k * E k j)) := by
      funext k
      exact Semiring.mul_assoc _ _ _
    rw [h, sumOn_mul_left]
    have hentry := congrFun (congrFun hEE i) j
    change sumOn is (fun k => E i k * E k j) = E i j at hentry
    rw [hentry, hc]
    simp [eye]
def stack {I J K : Type v} (A : Mat I K F) (T : Mat J K F) : Mat (I ⊕ J) K F :=
  fun x k => Sum.elim (fun i => A i k) (fun j => T j k) x

def concat {I J K : Type v} (B : Mat K I F) (S : Mat K J F) : Mat K (I ⊕ J) F :=
  fun k x => Sum.elim (fun i => B k i) (fun j => S k j) x

theorem actual_block_identity {I J K : Type v} (ks : List K)
    (A : Mat I K F) (B : Mat K I F) (S : Mat K J F) (T : Mat J K F)
    (hAB : matMul ks A B = eye I)
    (hAS : matMul ks A S = matZero I J)
    (hTB : matMul ks T B = matZero J I)
    (hTS : matMul ks T S = eye J) :
    matMul ks (stack A T) (concat B S) = eye (I ⊕ J) := by
  classical
  funext x y
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      change matMul ks A B i j = _
      rw [hAB]
      simp [eye]
    | inr j =>
      change matMul ks A S i j = _
      rw [hAS]
      simp [eye, matZero]
  | inr i =>
    cases y with
    | inl j =>
      change matMul ks T B i j = _
      rw [hTB]
      simp [eye, matZero]
    | inr j =>
      change matMul ks T S i j = _
      rw [hTS]
      simp [eye]

theorem one_defect_split_identity {I : Type v}
    (is : List I) (A B : Mat I I F) (i j : I) (c : F)
    (hn : is.Nodup) (ha : ∀ k, k ∈ is)
    (hAB : matMul is A B = eye I)
    (hc : c * actualDefect is A B i j = 1) :
    let E := actualDefect is A B
    let S : Mat I (PUnit.{v+1}) F := fun k _ => E k j
    let T : Mat (PUnit.{v+1}) I F := fun _ k => c * E i k
    matMul is (stack A T) (concat B S) = eye (I ⊕ PUnit.{v+1}) := by
  dsimp only
  obtain ⟨hAS,hTB,hTS⟩ := one_defect_augmentation is A B i j c hn ha hAB hc
  exact actual_block_identity is A B _ _ hAB hAS hTB hTS

end MatrixDefect

#print axioms actual_block_identity
#print axioms one_defect_split_identity

#print axioms actualDefect_left
#print axioms actualDefect_right
#print axioms actualDefect_idem
#print axioms one_defect_augmentation
#print axioms kron_interchange
#print axioms kron_eye
#print axioms matPower_split
#print axioms matMul_assoc
#print axioms eye_mul
#print axioms mul_eye
end RankFollowup.ActualMatrix
