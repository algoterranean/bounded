import Std
namespace Z1555

theorem forbiddenGuess {p c : Prop} (h : c → p) (hp : ¬p) : ¬c := by
  intro hc
  exact hp (h hc)

theorem controllableResidual {Y T : Type} (base : Y) (h : T → Y) (g : Y → Y)
    (combine : Y → Y → Y) (solve : ∃ t, combine (g base) (h t)=base) :
    ∃ y t, combine (g y) (h t)=y := by
  obtain ⟨t, ht⟩ := solve
  exact ⟨base,t,ht⟩

theorem affineControl (a b c k t : Int) (hk : k*a=1) :
    a*(k*(c+b*t))=c+b*t := by
  rw [← Int.mul_assoc, Int.mul_comm a k, hk, Int.one_mul]

theorem selectedPositive (w₁ w₂ : Prop) (h1 : w₁) (h2 : w₂) : w₁ ∧ w₂ := ⟨h1,h2⟩
theorem negativeProjection (w₁ w₂ : Prop) (h1 : ¬w₁) (h2 : ¬w₂) :
    ¬(w₁ ∨ w₂) := by
  intro h
  cases h with
  | inl h => exact h1 h
  | inr h => exact h2 h

def T (x y b c : Bool) : Bool × Bool :=
  let h := (x != b) && (y != c)
  (((x != b) != true) != h, (y != c) != true)

theorem controlledFixture : T true false false true=(true,false) := by decide

#print axioms forbiddenGuess
#print axioms controllableResidual
#print axioms affineControl
#print axioms selectedPositive
#print axioms negativeProjection
#print axioms controlledFixture
end Z1555
