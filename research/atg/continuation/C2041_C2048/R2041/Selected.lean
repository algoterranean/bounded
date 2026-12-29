import Std
namespace R2041

theorem phasePrior (i j k : Nat) (h : j<i) (h2 : k≤j) : k<i :=
  Nat.lt_of_le_of_lt h2 h

theorem freshLevel (i earliest : Nat) (newLevel : i≤earliest) (existsNow : earliest≤i) :
    earliest=i := Nat.le_antisymm existsNow newLevel

theorem survivalStep (prior eligible matched err now : Nat)
    (he : eligible≤prior)
    (hg : eligible≤2*matched+2*err)
    (hn : now=prior-eligible+matched) :
    prior≤2*now+2*err := by omega

theorem selectedSum (e1 e2 m1 m2 err1 err2 : Nat)
    (h1 : e1≤2*m1+2*err1) (h2 : e2≤2*m2+2*err2) :
    e1+e2≤2*(m1+m2)+2*(err1+err2) := by omega

theorem positiveMass (good target err : Nat)
    (h : target≤good+err) (strict : err<target) : 0<good := by omega

theorem staleGuard {F : Type} (prior : List F) (key : F)
    (truth sign : F → Bool) (stale : key∈prior)
    (good : ∀ x∈prior, sign x=truth x) : sign key=truth key := good key stale

#print axioms phasePrior
#print axioms freshLevel
#print axioms survivalStep
#print axioms selectedSum
#print axioms positiveMass
#print axioms staleGuard
end R2041
