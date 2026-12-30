import Lean
namespace RankFollowup.Cyclic
open Lean.Grind
variable {R : Type} [CommRing R]
variable {ι : Type} {L : Type}

def sumOn (f : ι → R) : List ι → R
  | [] => 0
  | i :: is => f i + sumOn f is

theorem sum_congr (f g : ι → R) (xs : List ι) (h : ∀ i, f i = g i) :
    sumOn f xs = sumOn g xs := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp only [sumOn, h, ih]

theorem sum_left (c : R) (f : ι → R) (xs : List ι) :
    sumOn (fun i => c * f i) xs = c * sumOn f xs := by
  induction xs with
  | nil => simp only [sumOn]; grind
  | cons i is ih => simp only [sumOn, ih]; grind

theorem sum_right (c : R) (f : ι → R) (xs : List ι) :
    sumOn (fun i => f i * c) xs = sumOn f xs * c := by
  induction xs with
  | nil => simp only [sumOn]; grind
  | cons i is ih => simp only [sumOn, ih]; grind

def dot (xs : List ι) (a b : ι → R) : R :=
  sumOn (fun i => a i * b i) xs

def outer (b a : ι → R) : ι → ι → R := fun i j => b i * a j

def mm (xs : List ι) (A B : ι → ι → R) : ι → ι → R :=
  fun i j => sumOn (fun k => A i k * B k j) xs

def pathMat (xs : List ι) (a b : L → ι → R) (i : L) : List L → ι → ι → R
  | [] => outer (b i) (a i)
  | j :: js => mm xs (outer (b i) (a i)) (pathMat xs a b j js)

def pathScalar (xs : List ι) (a b : L → ι → R) (i : L) : List L → R
  | [] => 1
  | j :: js => dot xs (a i) (b j) * pathScalar xs a b j js

def lastLabel (i : L) : List L → L
  | [] => i
  | j :: js => lastLabel j js

theorem path_closed (xs : List ι) (a b : L → ι → R)
    (i : L) (js : List L) (u v : ι) :
    pathMat xs a b i js u v =
      b i u * pathScalar xs a b i js * a (lastLabel i js) v := by
  induction js generalizing i u v with
  | nil => simp only [pathMat, outer, pathScalar, lastLabel]; grind
  | cons j js ih =>
    simp only [pathMat, mm, outer, pathScalar, lastLabel]
    have h : sumOn (fun k => b i u * a i k * pathMat xs a b j js k v) xs =
        sumOn (fun k => b i u * (a i k * b j k) *
          (pathScalar xs a b j js * a (lastLabel j js) v)) xs := by
      apply sum_congr
      intro k
      rw [ih]
      grind
    rw [h, sum_right, sum_left]
    simp only [dot]
    grind

def trace (xs : List ι) (A : ι → ι → R) : R :=
  sumOn (fun i => A i i) xs

theorem cyclic_trace_exact (xs : List ι) (a b : L → ι → R)
    (i : L) (js : List L) :
    trace xs (pathMat xs a b i js) =
      pathScalar xs a b i js * dot xs (a (lastLabel i js)) (b i) := by
  unfold trace
  have h : sumOn (fun u => pathMat xs a b i js u u) xs =
      sumOn (fun u => pathScalar xs a b i js *
         (a (lastLabel i js) u * b i u)) xs := by
    apply sum_congr
    intro u
    rw [path_closed]
    grind
  rw [h, sum_left]
  rfl

#print axioms path_closed
#print axioms cyclic_trace_exact
end RankFollowup.Cyclic
