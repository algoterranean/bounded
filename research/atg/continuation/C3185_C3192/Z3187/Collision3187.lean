import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
namespace ATG.Collision3187
variable {K : Type*} [Field K]

-- Exact slice coordinates for A=D1⊕W and B=D3+J⊗3 (char2).
def bSlice (a b c : K) (i j : Fin 3) : K :=
    if i=j then (if i=0 then a else if i=1 then b else c)+(a+b+c) else a+b+c
def aSlice (a b c : K) (i j : Fin 3) : K :=
    if i=0 ∧ j=0 then a else if i=1 ∧ j=1 then c else if (i=1∧j=2)∨(i=2∧j=1) then b else 0

theorem minor_zero (u v : Fin 3→K) (i j k l : Fin 3) :
    (u i*v k)*(u j*v l)-(u i*v l)*(u j*v k)=0 := by ring

/-- No nonzero slice of B is rank-one (over an arbitrary characteristic
  two extension; the algebraic argument itself needs no char assumption). -/
theorem b_no_rankOne (a b c : K) (u v : Fin 3→K)
    (h : ∀ i j,u i*v j=bSlice a b c i j) : a=0 ∧ b=0 ∧ c=0 := by
  let s:=a+b+c
  have ha : s*a=0 := by
    have hm:=minor_zero u v 0 1 0 2
    rw [h 0 0,h 1 2,h 0 2,h 1 0] at hm
    simp [bSlice] at hm
    dsimp [s]
    calc
      (a+b+c)*a = (a+(a+b+c))*(a+b+c)-(a+b+c)*(a+b+c) := by ring
      _=0 := hm
  have hb : s*b=0 := by
    have hm:=minor_zero u v 1 0 1 2
    rw [h 1 1,h 0 2,h 1 2,h 0 1] at hm
    simp [bSlice] at hm
    dsimp [s]
    calc
      (a+b+c)*b = (b+(a+b+c))*(a+b+c)-(a+b+c)*(a+b+c) := by ring
      _=0 := hm
  have hc : s*c=0 := by
    have hm:=minor_zero u v 2 0 2 1
    rw [h 2 2,h 0 1,h 2 1,h 0 2] at hm
    simp [bSlice] at hm
    dsimp [s]
    calc
      (a+b+c)*c = (c+(a+b+c))*(a+b+c)-(a+b+c)*(a+b+c) := by ring
      _=0 := hm
  by_cases hs:s=0
  · have hab : a*b=0 := by
      have hm:=minor_zero u v 0 1 0 1
      rw [h 0 0,h 1 1,h 0 1,h 1 0] at hm
      simpa [bSlice,show a+b+c=0 from hs] using hm
    have hac : a*c=0 := by
      have hm:=minor_zero u v 0 2 0 2
      rw [h 0 0,h 2 2,h 0 2,h 2 0] at hm
      simpa [bSlice,show a+b+c=0 from hs] using hm
    have hbc : b*c=0 := by
      have hm:=minor_zero u v 1 2 1 2
      rw [h 1 1,h 2 2,h 1 2,h 2 1] at hm
      simpa [bSlice,show a+b+c=0 from hs] using hm
    by_cases h₀:a=0
    · have hsum : b+c=0 := by simpa [s,h₀] using hs
      rcases mul_eq_zero.mp hbc with h₁|h₂
      · exact ⟨h₀,h₁,by simpa [h₁] using hsum⟩
      · exact ⟨h₀,by simpa [h₂] using hsum,h₂⟩
    · have h₁ := (mul_eq_zero.mp hab).resolve_left h₀
      have h₂ := (mul_eq_zero.mp hac).resolve_left h₀
      exact ⟨by simpa [s,h₁,h₂] using hs,h₁,h₂⟩
  · exact ⟨(mul_eq_zero.mp ha).resolve_left hs,(mul_eq_zero.mp hb).resolve_left hs,(mul_eq_zero.mp hc).resolve_left hs⟩

/-- The A slice has only two possible nonzero rank-one lines:
  scalar block or W's unique rank-one line. -/
theorem a_rankOne_support (a b c : K) (u v : Fin 3→K)
    (h : ∀ i j,u i*v j=aSlice a b c i j) : b=0 ∧ a*c=0 := by
  have hm:=minor_zero u v 1 2 1 2
  rw [h 1 1,h 2 2,h 1 2,h 2 1] at hm
  have hb:b*b=0 := by
    have hh:-(b*b)=0 := by simpa [aSlice] using hm
    exact neg_eq_zero.mp hh
  have hn:=minor_zero u v 0 1 0 1
  rw [h 0 0,h 1 1,h 0 1,h 1 0] at hn
  exact ⟨(mul_eq_zero.mp hb).elim id id,by simpa [aSlice] using hn⟩

/-- A literal rank-one scalar slice exhibits inequivalence to B. -/
theorem a_scalar_slice : ∀ i j, (if i=0 then (1:K) else 0) * (if j=0 then (1:K) else 0) = aSlice 1 0 0 i j := by
  intro i j;fin_cases i <;> fin_cases j <;> simp [aSlice]

-- Positive divisor support is downward-closed, allowing safe extension
-- only from a known positive divisor without omitting a genuine factor.
def Pos (D : Nat→Prop) (a : Nat) : Prop := ∃ d, D d ∧ a∣d

theorem pos_down (D:Nat→Prop) (a b:Nat) (h:a∣b) : Pos D b→Pos D a := by
  rintro ⟨d,hd,hdiv⟩;exact ⟨d,hd,dvd_trans h hdiv⟩

theorem positive_edge (D:Nat→Prop) (a p:Nat) (h:Pos D (a*p)) : Pos D a ∧ Pos D p :=
  ⟨pos_down D a (a*p) (dvd_mul_right a p) h,pos_down D p (a*p) (dvd_mul_left p a) h⟩

#print axioms minor_zero
#print axioms b_no_rankOne
#print axioms a_rankOne_support
#print axioms a_scalar_slice
#print axioms pos_down
#print axioms positive_edge
end ATG.Collision3187
