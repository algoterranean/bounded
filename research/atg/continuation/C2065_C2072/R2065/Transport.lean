import Std
namespace R2065

theorem sameMask (mass eligible matched next err : Nat)
  (hm : eligible ≤ mass) (hh : eligible ≤ 2*matched+err)
  (hn : next=mass-eligible+matched) : mass≤2*next+err := by omega

theorem constantMass (hidden good1 good2 good3 a b c : Nat)
  (h1 : hidden≤2*good1+a) (h2 : good1≤2*good2+b)
  (h3 : good2≤2*good3+c) : hidden≤8*good3+4*c+2*b+a := by omega

theorem safeOrTotal {V : Type} (valid safe : V → Prop) :
  (∃ v, valid v ∧ safe v) ∨ (∀ v, valid v → ¬safe v) := by
  classical
  by_cases h : ∃ v, valid v ∧ safe v
  · exact Or.inl h
  · exact Or.inr (fun v hv hs => h ⟨v,hv,hs⟩)

theorem transportWitness {V W : Type} (valid : V → Prop) (first : W → Prop)
  (out : V → W) (sat : ∃ v, valid v)
  (all : ∀ v, valid v → first (out v)) : ∃ w, first w := by
  obtain ⟨v,hv⟩ := sat
  exact ⟨out v,all v hv⟩

theorem realizedObservation {V B W : Type} (valid : V → Prop) (first : W → Prop)
  (obs : V → B) (forecast : B → W) (roster : List B)
  (cover : ∀ v, valid v → obs v∈roster)
  (sat : ∃ v, valid v) (all : ∀ v, valid v → first (forecast (obs v))) :
  ∃ b∈roster, first (forecast b) := by
  obtain ⟨v,hv⟩ := sat
  exact ⟨obs v,cover v hv,all v hv⟩

theorem failedRosterContradiction {W : Type} (valid : W → Prop)
  (roster : List W) (fail : ∀ w∈roster, ¬valid w)
  (recover : ∃ w∈roster, valid w) : False := by
  obtain ⟨w,hw,hv⟩ := recover
  exact fail w hw hv

#print axioms sameMask
#print axioms constantMass
#print axioms safeOrTotal
#print axioms transportWitness
#print axioms realizedObservation
#print axioms failedRosterContradiction
end R2065
