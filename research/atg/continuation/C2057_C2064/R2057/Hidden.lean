import Std
namespace R2057

theorem survivalStep (prior eligible hit next err : Nat)
  (he : eligible ≤ prior) (hh : eligible ≤ 2*hit+err)
  (hn : next=prior-eligible+hit) : prior≤2*next+err := by omega

theorem threeConditional (replay good1 good2 good3 e1 e2 e3 : Nat)
  (h1 : replay≤2*good1+e1) (h2 : good1≤2*good2+e2)
  (h3 : good2≤2*good3+e3) : replay≤8*good3+4*e3+2*e2+e1 := by omega

theorem winningForcesHidden (replay good1 good2 e1 e2 e3 : Nat)
  (h1 : replay≤2*good1+e1) (h2 : good1≤2*good2+e2)
  (h3 : good2≤e3) : replay≤4*e3+2*e2+e1 := by omega

theorem hiddenValid {W : Type} (Valid : W → Prop) [DecidablePred Valid]
  (submitted : W) (finder : Option W)
  (uses : Valid submitted → finder=some submitted)
  (fail : finder=none) : ¬ Valid submitted := by
  intro h
  rw [uses h] at fail
  contradiction

theorem sameRawInherits {F : Type} (truth sign : F → Bool)
  (a b : F) (eq : a=b) (good : sign a=truth a) : sign b=truth b := by
  rw [← eq]
  exact good

theorem absorbedEither (mass passing hidden target err : Nat)
  (h : mass≤passing+hidden) (lb : target≤mass+err)
  (win : passing=0) : target≤hidden+err := by omega

#print axioms survivalStep
#print axioms threeConditional
#print axioms winningForcesHidden
#print axioms hiddenValid
#print axioms sameRawInherits
#print axioms absorbedEither
end R2057
