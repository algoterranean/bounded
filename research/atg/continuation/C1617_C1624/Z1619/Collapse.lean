import Std
namespace CycleZ1619
theorem false_trans {A : Type} (a b c : A) (h : a ≠ c) :
    a ≠ b ∨ b ≠ c := by
  classical
  by_cases hab : a=b
  · exact Or.inr (fun hbc => h (hab.trans hbc))
  · exact Or.inl hab
theorem false_cong₂ {A B C : Type} (f : A → B → C) (a a' : A) (b b' : B)
    (h : f a b ≠ f a' b') : a ≠ a' ∨ b ≠ b' := by
  classical
  by_cases ha : a=a'
  · exact Or.inr (fun hb => h (by rw [ha,hb]))
  · exact Or.inl ha
theorem false_conflict {A : Type} (J Val : A → Prop) (t : A → A)
    (transport : ∀ w, Val w → J (t w)) (omitJ : ∀ z, ¬ J z)
    (w : A) : ¬ Val w := fun h => omitJ (t w) (transport w h)
def oldPolarityQ (physicalYes witnessValid proposedValid : Bool) : Bool :=
    if physicalYes then witnessValid else !proposedValid
theorem false_completed_Q (y v w : Bool) (completion : y=true → v=true)
    (h : oldPolarityQ y v w = false) : y=false ∧ w=true := by
  cases y <;> cases v <;> cases w <;> simp_all [oldPolarityQ]
theorem cut_risk_impossible (riskA riskB size : Nat) (cover : size ≤ riskA+riskB)
    (strict : riskA+riskB < size) : False := by omega
theorem cut_zero_conflict (d a b : Nat) (h : d ≤ a+b) (ha : a=0)
    (hb : b=0) (hd : d=1) : False := by omega
#print axioms false_trans
#print axioms false_cong₂
#print axioms false_conflict
#print axioms false_completed_Q
#print axioms cut_risk_impossible
#print axioms cut_zero_conflict
end CycleZ1619
