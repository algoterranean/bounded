import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
namespace ATG.C3147

-- Algebraic selector laws, no assertion about arbitrary extension codecs.
def h2 {K:Type*} [Semiring K] (t:K):K := t*t+t+1
def h3 {K:Type*} [Semiring K] (t:K):K := t*t*t+t+1
def selector {K:Type*} [Semiring K] (t:K):K := h2 t*h3 t

theorem selector_root {K:Type*} [Field K] (t:K):
    selector t=0 ↔ h2 t=0 ∨ h3 t=0 := by
  exact mul_eq_zero

theorem switch_dichotomy {K I:Type*} [Field K] (t:K) (p:I→K) :
    (∀i,selector t*p i=0) ↔ (h2 t=0 ∨ h3 t=0) ∨ ∀i,p i=0 := by
  classical
  constructor
  · intro h
    by_cases hc:selector t=0
    · exact Or.inl ((selector_root t).mp hc)
    · exact Or.inr (fun i=>(mul_eq_zero.mp (h i)).resolve_left hc)
  · intro h i
    rcases h with h|h
    · rw [(selector_root t).mpr h,zero_mul]
    · rw [h i,mul_zero]

theorem Boolean_field {K:Type*} [Field K] (x:K) :
    x*x=x ↔ x=0∨x=1 := by
  constructor
  · intro h
    have hz:x*(x-1)=0:=by rw [mul_sub,mul_one,h,sub_self]
    rcases mul_eq_zero.mp hz with h|h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  · rintro (rfl|rfl) <;> simp

-- Exact binary polynomial operations on small paid fixed field degrees.
-- This tests the literal low-bit coefficient code, not a claim of generic
-- irreducibility or field-subfield theorem in Lean.
abbrev rawProd (e a b:Nat):Nat :=
  (List.range e).foldl (fun z j=>if b.testBit j then z ^^^ (a <<< j) else z) 0
abbrev rawMod (e f a:Nat):Nat :=
  ((List.range e).reverse).foldl (fun z i=>if z.testBit (e+i) then z ^^^ (f <<< i) else z) a
abbrev rawMul (e f a b:Nat):Nat := rawMod e f (rawProd e a b)
abbrev rawH2 (e f t:Nat):Nat := rawMul e f t t ^^^ t ^^^ 1
abbrev rawH3 (e f t:Nat):Nat := rawMul e f (rawMul e f t t) t ^^^ t ^^^ 1
abbrev rawSelector (e f t:Nat):Nat := rawMul e f (rawH2 e f t) (rawH3 e f t)
abbrev roots (e f:Nat):List Nat :=
  (List.range (2^e)).filter (fun t=>rawSelector e f t=0)

theorem roots_F2 : roots 1 3 = [] := by decide +kernel
theorem roots_GF4 : roots 2 7 = [2,3] := by decide +kernel
theorem roots_GF8 : roots 3 11 = [2,4,6] := by decide +kernel
theorem roots_GF32 : roots 5 37 = [] := by decide +kernel
theorem roots_GF16 : (roots 4 19).length=2 := by decide +kernel
theorem roots_GF64 : (roots 6 67).length=5 := by decide +kernel

#print axioms selector_root
#print axioms switch_dichotomy
#print axioms Boolean_field
#print axioms roots_F2
#print axioms roots_GF4
#print axioms roots_GF8
#print axioms roots_GF32
#print axioms roots_GF16
#print axioms roots_GF64
end ATG.C3147
