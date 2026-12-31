import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NoncommRing
namespace ATG.Split3220
open scoped BigOperators

variable {X Y Z I : Type*} [AddCommMonoid X] [AddCommMonoid Y] [AddCommMonoid Z]
variable [Fintype I]

def W (F : Y →+ Z) (Q : Z →+ Z) (R : I → X →+ Z)
    (x : X) (ys : I → Y) : I → Z :=
  fun j => Q (R j x) + F (ys j)

def Wleft (S : Z →+ Y) (Q : Z →+ Z) (T : I → Z →+ X)
    (zs : I → Z) : X × (I → Y) :=
  (∑ j : I, T j (Q (zs j)), fun j => S (zs j))

/-- Rectangular split inverse from the exact projector relations. -/
theorem Wleft_W (F : Y →+ Z) (Q : Z →+ Z) (S : Z →+ Y)
    (R : I → X →+ Z) (T : I → Z →+ X)
    (hSF : ∀ y, S (F y) = y)
    (hQF : ∀ y, Q (F y) = 0)
    (hSQ : ∀ z, S (Q z) = 0)
    (hQQ : ∀ z, Q (Q z) = Q z)
    (hSum : ∀ x, (∑ j : I, T j (Q (R j x))) = x)
    (x : X) (ys : I → Y) :
    Wleft S Q T (W F Q R x ys) = (x,ys) := by
  simp only [Wleft,W,map_add,hQF,hSQ,hSF,hQQ,add_zero,zero_add,hSum]

section Ring
variable {A : Type*} [Ring A]
theorem projector_id (F S : A) (h : S*F=1) :
    (1-F*S)*(1-F*S)=1-F*S := by
  calc
    _ = 1-F*S-F*S+F*(S*F)*S := by noncomm_ring
    _ = _ := by rw [h];noncomm_ring

theorem projector_annihilate (F S : A) (h : S*F=1) :
    (1-F*S)*F=0 ∧ S*(1-F*S)=0 := by
  constructor
  · calc
      _ = F-F*(S*F) := by noncomm_ring
      _ = 0 := by rw [h];simp
  · calc
      _ = S-(S*F)*S := by noncomm_ring
      _ = 0 := by rw [h];simp

theorem column_inverse (E : A) (h : E*E=0) :
    (1+E)*(1-E)=1 ∧ (1-E)*(1+E)=1 := by
  constructor
  · calc
      _ = 1-E*E := by noncomm_ring
      _ = 1 := by rw [h];simp
  · calc
      _ = 1-E*E := by noncomm_ring
      _ = 1 := by rw [h];simp

/-- One matrix-ring error identity, applicable via block matrix embeddings. -/
theorem displacement_error (F C L M Q E V Ainv B U D Dp S : A)
    (hC : C=Ainv*B) (hL : L*F=Dp*E*V)
    (hM : M= -Dp) (hQ : Q=1-F*S)
    (hS : S=Ainv*U) (hF : F= D*V) :
    F*C-L*F-M*Q*E*V =
      F*Ainv*(B-U*E*V)+(D*V-Dp*F)*S*E*V := by
  rw [hC,hM,hQ,hL,hS,hF]
  noncomm_ring
end Ring

/-- Dropping first row and column preserves the trailing product if
    the first row of the right factor is zero in every trailing column. -/
theorem trailing_product {R : Type*} [CommRing R] {m a : Nat}
    (L : Fin (a+1) → Fin (m+1) → R)
    (W : Fin (m+1) → Fin (a+1) → R)
    (h : ∀ j : Fin a, W 0 j.succ = 0)
    (i j : Fin a) :
    (∑ t : Fin (m+1), L i.succ t * W t j.succ) =
      ∑ t : Fin m, L i.succ t.succ * W t.succ j.succ := by
  rw [Fin.sum_univ_succ,h,mul_zero,zero_add]

#print axioms Wleft_W
#print axioms projector_id
#print axioms projector_annihilate
#print axioms column_inverse
#print axioms displacement_error
#print axioms trailing_product
end ATG.Split3220
