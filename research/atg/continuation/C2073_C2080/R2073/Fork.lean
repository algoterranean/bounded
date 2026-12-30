import Std
namespace R2073

theorem maskUnion (a b overlap covered eta : Nat)
    (ha : a≤2*eta) (hb : b≤2*eta)
    (hc : covered≤a+b-overlap) : covered≤4*eta := by omega

theorem replayableSmall (r p q a b c : Nat)
    (h1 : r≤2*p+a) (h2 : p≤2*q+b) (h3 : q≤4*c) :
    r≤16*c+2*b+a := by omega

theorem obstructionMass (h p q obs a b c : Nat)
    (h1 : h≤2*p+a) (h2 : p≤2*q+b) (h3 : q≤obs+4*c) :
    h≤4*obs+16*c+2*b+a := by omega

theorem forkMass (yes cheap remain good eta : Nat)
    (hc : cheap≤4*eta) (hr : yes≤cheap+remain)
    (hg : remain≤2*good+eta) : yes≤2*good+5*eta := by omega

theorem positiveFork {V U : Type} (first : V → Prop) (second : V → U → Prop)
    (thirdSat : V → U → Prop) (thirdCanPass : V → U → Prop)
    (ifSat : ∀ v w, first v → second v w → thirdSat v w → thirdCanPass v w)
    (win : ∀ v w, first v → second v w → ¬ thirdCanPass v w) :
    ∀ v w, first v → second v w → ¬thirdSat v w := by
  intro v w hv hw hs
  exact win v w hv hw (ifSat v w hv hw hs)

theorem negativeFork {V : Type} (first validThird canPass : V → Prop)
    (ifInvalid : ∀ v, first v → ¬validThird v → canPass v)
    (win : ∀ v, first v → ¬canPass v) : ∀ v, first v → validThird v := by
  classical
  intro v hv
  by_cases h : validThird v
  · exact h
  · exact False.elim (win v hv (ifInvalid v hv h))

theorem unknownIfWin {F : Type} (known canPass : F → Prop)
    (f : F) (h : known f → canPass f) (win : ¬canPass f) :
    ¬known f := fun hk => win (h hk)

#print axioms maskUnion
#print axioms replayableSmall
#print axioms obstructionMass
#print axioms forkMass
#print axioms positiveFork
#print axioms negativeFork
#print axioms unknownIfWin
end R2073
