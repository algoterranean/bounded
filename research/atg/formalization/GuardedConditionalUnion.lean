import GuardedVerifiedErasure

/-! Finite conditional union bound used in Paper III Rev941 joint
omission. The two candidate portfolios may be arbitrarily correlated.
Only the uniform fixed-other-input conditional success bounds are
required. No claim is made here that the circuit/resource families
already satisfy them. -/
namespace ATG.GuardedOrbitCover
open Finset BigOperators
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable [Nonempty X] [Nonempty Y]

theorem conditional_pair_avoidance (A B : X→Y→Prop)
    [∀ x y, Decidable (A x y)] [∀ x y, Decidable (B x y)]
    (hA : ∀ y,3*((Finset.univ : Finset X).filter (fun x=>A x y)).card≤Fintype.card X)
    (hB : ∀ x,3*((Finset.univ : Finset Y).filter (fun y=>B x y)).card≤Fintype.card Y) :
    ∃ x y,¬A x y ∧ ¬B x y := by
  classical
  let C : Nat := ∑ y : Y,((Finset.univ : Finset X).filter (fun x=>A x y)).card
  let D : Nat := ∑ x : X,((Finset.univ : Finset Y).filter (fun y=>B x y)).card
  have hC : 3*C≤Fintype.card Y*Fintype.card X := by
    dsimp [C]
    rw [Finset.mul_sum]
    calc
      _≤∑ _y : Y,Fintype.card X := Finset.sum_le_sum (fun y _=>hA y)
      _=_ := by simp
  have hD : 3*D≤Fintype.card X*Fintype.card Y := by
    dsimp [D]
    rw [Finset.mul_sum]
    calc
      _≤∑ _x : X,Fintype.card Y := Finset.sum_le_sum (fun x _=>hB x)
      _=_ := by simp
  by_contra! hbad
  have hcover : ∀ x y,1≤(if A x y then 1 else 0)+(if B x y then 1 else 0) := by
    intro x y
    by_cases ha:A x y
    · simp [ha]
    · have hb := hbad x y ha
      simp [ha,hb]
  have hsum : (∑ x : X,∑ y : Y,1) ≤
      ∑ x : X,∑ y : Y,((if A x y then 1 else 0)+(if B x y then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro x _
    exact Finset.sum_le_sum (fun y _=>hcover x y)
  have hprod : (∑ _x : X,∑ _y : Y,1)=Fintype.card X*Fintype.card Y := by simp
  rw [hprod] at hsum
  simp only [Finset.sum_add_distrib] at hsum
  have hAeq : (∑ x : X,∑ y : Y,if A x y then 1 else 0)=C := by
    rw [Finset.sum_comm]
    simp only [C,Finset.card_filter]
  have hBeq : (∑ x : X,∑ y : Y,if B x y then 1 else 0)=D := by
    simp only [D,Finset.card_filter]
  rw [hAeq,hBeq] at hsum
  rw [Nat.mul_comm (Fintype.card Y) (Fintype.card X)] at hC
  have hpos := Nat.mul_pos (Fintype.card_pos (α:=X)) (Fintype.card_pos (α:=Y))
  omega

#print axioms conditional_pair_avoidance
end
end ATG.GuardedOrbitCover
