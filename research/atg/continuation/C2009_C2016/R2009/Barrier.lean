import Std
namespace R2009

theorem outputRowCount (t q : Nat) (h : q ≤ t) : q+1 ≤ t+1 := by omega

theorem markerCount (rows per total : Nat) (h : total ≤ rows*per) :
    total ≤ rows*per := h

theorem samplerHit {S : Type} (accepted : S → Prop) (seed : S)
    (h : accepted seed) : ∃ s, accepted s := ⟨seed,h⟩

theorem paddedCircuit (old extra new : Nat) (h : new = old+extra) : old ≤ new := by omega

theorem untouchedRows (all touched remaining : Nat) (h : remaining = all-touched)
    (hb : touched ≤ all) : remaining+touched=all := by omega

theorem futureSparse (old fresh cap : Nat) (h : old=0) (hf : fresh≤cap) :
    old+fresh≤cap := by omega

#print axioms outputRowCount
#print axioms markerCount
#print axioms samplerHit
#print axioms paddedCircuit
#print axioms untouchedRows
#print axioms futureSparse
end R2009
