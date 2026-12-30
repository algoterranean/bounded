import Std
namespace R2081

theorem certSound (Q1 Q2 Sat3 Q3 Winning : Prop)
    (h1 : Q1) (h2 : Q2) (ifSat : Sat3 → Q3)
    (wins : Winning → ¬(Q1 ∧ Q2 ∧ Q3)) (hw : Winning) : ¬Sat3 := by
  intro hs
  exact wins hw ⟨h1,h2,ifSat hs⟩

theorem signCoverage (total accept agreements err : Nat)
    (h : total + accept≤2*agreements)
    (hb : 2*agreements≤total+2*err) : accept≤2*err := by omega

theorem unionCoverage (a b both cover err : Nat)
    (ha : a≤2*err) (hb : b≤2*err) (hc : cover≤a+b-both) :
    cover≤4*err := by omega

theorem noShortCert {C : Type} (check : C → Prop) (len : C → Nat) (b : Nat)
    (unknown : ∀ c, len c≤b → ¬check c) (c : C)
    (hc : check c) : b<len c := by
  by_cases h : len c≤b
  · exact False.elim (unknown c h hc)
  · omega

theorem rankDrop (d p : Nat) (h : d=p+1) : p<d := by omega

theorem rankNotCycle {F : Type} (rank : F → Nat) (a b : F)
    (h1 : rank b<rank a) (h2 : rank a<rank b) : False := by omega

theorem returnedLocalPass (valid : Bool) :
    (if valid then valid=true else valid=false) := by cases valid <;> simp

theorem returnedMatch (Q1 Q2 Q3 : Prop) (h1:Q1) (h2:Q2) (h3:Q3)
    (win : ¬(Q1∧Q2∧Q3)) : False := win ⟨h1,h2,h3⟩

theorem outsideImageNoIncoming {F : Type} (P : F → Option F) (inImage : F → Prop)
    (lands : ∀ a b, P a = some b → inImage b)
    (target : F) (outside : ¬inImage target) :
    ∀ a, P a ≠ some target := fun a h => outside (lands a target h)

#print axioms outsideImageNoIncoming
#print axioms certSound
#print axioms signCoverage
#print axioms unionCoverage
#print axioms noShortCert
#print axioms rankDrop
#print axioms rankNotCycle
#print axioms returnedLocalPass
#print axioms returnedMatch
end R2081
