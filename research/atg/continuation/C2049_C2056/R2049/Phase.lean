import Std
namespace R2049

theorem inheritsPolarity {F : Type} (truth : F → Bool) (color : F → Nat)
    (sign : Nat → Bool) (a b : F) (hc : color a = color b)
    (ht : truth a = truth b) (good : sign (color a) = truth a) :
    sign (color b) = truth b := by
  rw [← hc, ← ht]
  exact good

theorem normalizedPolarity {F N : Type} (truth : F → Bool) (nt : N → Bool)
    (norm : F → N) (correct : ∀ f, truth f = nt (norm f))
    (a b : F) (h : norm a = norm b) : truth a = truth b := by
  rw [correct a, correct b, h]

theorem newColorAbove {c top : Nat} (h : top < c) : ¬ c ≤ top := by omega

theorem filtrationSurvival (prior eligible hits next err : Nat)
    (he : eligible ≤ prior) (hh : eligible ≤ 2*hits+err)
    (hn : next=prior-eligible+hits) : prior ≤ 2*next+err := by omega

theorem threePhaseBound (all p q t a b c : Nat)
    (h1 : all≤2*p+a) (h2 : p≤2*q+b) (h3 : q≤2*t+c) :
    all≤8*t+4*c+2*b+a := by omega

theorem noOppositeColor {F : Type} (truth : F → Bool) (color : F → Nat)
    (sign : Nat → Bool) (a b : F) (hc : color a=color b)
    (ho : truth a≠truth b) : ¬ (sign (color a)=truth a ∧ sign (color b)=truth b) := by
  intro ⟨ha,hb⟩
  apply ho
  rw [← ha, ← hb, hc]

#print axioms inheritsPolarity
#print axioms normalizedPolarity
#print axioms newColorAbove
#print axioms filtrationSurvival
#print axioms threePhaseBound
#print axioms noOppositeColor
end R2049
