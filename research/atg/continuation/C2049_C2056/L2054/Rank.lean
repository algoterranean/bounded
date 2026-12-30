import Std
namespace L2054

theorem survival (p a m q η : Nat)
    (ha : a ≤ p) (hm : a ≤ 2*m + η) (hq : q = p-a+m) :
    p ≤ 2*q + η := by omega

theorem priorSign (truth sign first : Bool) (h : sign = first) (c : truth = first) :
    sign = truth := by rw [h,c]

theorem stopOrContinue (known mixed ordered matchSign : Bool)
    (h : known = false) (hm : mixed = false) (ho : ordered = true)
    (hs : matchSign = true) :
    (if known then true else if mixed then true else if ordered then matchSign else true) = true := by
  simp [h,hm,ho,hs]

theorem positiveAfterTwo (p q r η₁ η₂ : Nat)
    (h₁ : p ≤ 2*q+η₁) (h₂ : q ≤ 2*r+η₂)
    (hb : η₁+2*η₂ < p) : 0<r := by omega

theorem mixedTruth {A : Type} (rank : A → Nat) (truth : A → Bool)
    (label : Nat → Bool) (x y : A) (hre : rank x = rank y)
    (hdi : truth x ≠ truth y) :
    ¬ (label (rank x) = truth x ∧ label (rank y) = truth y) := by
  intro h
  apply hdi
  calc
    truth x = label (rank x) := h.1.symm
    _ = label (rank y) := congrArg label hre
    _ = truth y := h.2

#print axioms survival
#print axioms priorSign
#print axioms stopOrContinue
#print axioms positiveAfterTwo
#print axioms mixedTruth
end L2054
