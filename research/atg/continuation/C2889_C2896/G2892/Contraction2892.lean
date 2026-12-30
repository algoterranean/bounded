import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace ATG.Contraction2892

def ev {R : Type*} [CommRing R] (h P M : R) : R := h*(P+M)
def od {R : Type*} [CommRing R] (h P M : R) : R := h*(P-M)

def plusP {R : Type*} [CommRing R] : List (R×R) → R
 | [] => 1
 | (a,b)::xs => (a+b)*plusP xs

def minusP {R : Type*} [CommRing R] : List (R×R) → R
 | [] => 1
 | (a,b)::xs => (a-b)*minusP xs

-- Actual recursive enumeration of parity assignments, avoiding abstract
-- cardinality assumptions in the component-level Boolean sum.
def sums {R : Type*} [CommRing R] : List (R×R) → R×R
 | [] => (1,0)
 | (a,b)::xs => let (E,O) := sums xs; (a*E+b*O,b*E+a*O)

theorem parity_expansion {R : Type*} [CommRing R] (h:R) (hh : h+h=1)
    (xs : List (R×R)) :
    sums xs = (ev h (plusP xs) (minusP xs), od h (plusP xs) (minusP xs)) := by
  induction xs with
  | nil =>
    apply Prod.ext
    · change 1 = h*(1+1)
      calc
        1 = h+h := hh.symm
        _ = _ := by ring
    · change 0 = h*(1-1)
      ring
  | cons a xs ih =>
    rcases a with ⟨a,b⟩
    simp only [sums,ih,ev,od,plusP,minusP]
    apply Prod.ext <;> simp <;> ring

-- A bridge splits the even-parity constraint into both-even or both-odd.
theorem bridge {R : Type*} [CommRing R] (h PA MA PB MB : R) (hh : h+h=1) :
    ev h (PA*PB) (MA*MB) = ev h PA MA * ev h PB MB + od h PA MA * od h PB MB := by
  unfold ev od
  have H : h*h+h*h=h := by
    calc
      h*h+h*h = h*(h+h) := by ring
      _ = h := by rw [hh]; simp
  calc
    h*(PA*PB+MA*MB) = (h*h+h*h)*(PA*PB+MA*MB) := by rw [H]
    _ = _ := by ring

-- Swapping both endpoints preserves even/odd phase of a connected component.
theorem double_swap {R : Type*} [CommRing R] (h P M a b c d : R) :
    ev h (P*(a+b)*(c+d)) (M*(a-b)*(c-d)) =
    ev h (P*(b+a)*(d+c)) (M*(b-a)*(d-c)) := by
  unfold ev
  ring

theorem single_swap {R : Type*} [CommRing R] (h P M a b : R) :
    ev h (P*(b+a)) (M*(b-a)) = od h (P*(a+b)) (M*(a-b)) := by
  unfold ev od
  ring

-- Nonbridge cycle rank halves: both edge assignments contribute the same
-- component factor, parent scale = 2×child scale.
theorem nonbridge {R : Type*} [CommRing R] (u p : R) :
    (u+u)*p = u*p+u*p := by ring

theorem isolate {R : Type*} [CommRing R] (h a b : R) (hh : h+h=1) :
    ev h (a+b) (a-b)=a := by
  unfold ev
  calc
    h*(a+b+(a-b)) = (h+h)*a := by ring
    _ = a := by rw [hh]; simp

theorem odd_root_zero {R : Type*} [CommRing R] (h P : R) :
    ev h P (-P)=0 := by simp [ev]

#print axioms parity_expansion
#print axioms bridge
#print axioms double_swap
#print axioms single_swap
#print axioms nonbridge
#print axioms isolate
#print axioms odd_root_zero
end ATG.Contraction2892
