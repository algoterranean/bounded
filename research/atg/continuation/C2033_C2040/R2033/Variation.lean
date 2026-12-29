import Std
namespace R2033

theorem stableWitness {K W : Type} (old new : K → Option W)
    (preserve : ∀ k w, old k = some w → new k = some w)
    (k : K) (w : W) (h : old k = some w) : new k = some w :=
  preserve k w h

theorem failedTranscriptNoRepeat {K W : Type} (old new : K → Option W)
    (k : K) (w : W) (inserted : new k = some w)
    (oldNo : old k = none)
    (sameResponse : old k = new k) : False := by
  rw [oldNo, inserted] at sameResponse
  contradiction

theorem finiteClassBound (prefixCount choices subtotal bound : Nat)
    (h1 : subtotal ≤ prefixCount*choices)
    (h2 : prefixCount*choices ≤ bound) : subtotal ≤ bound :=
  Nat.le_trans h1 h2

theorem indexDrop (old new mult : Nat) (h : old = new*mult)
    (hm : 2 ≤ mult) : 2*new ≤ old := by
  rw [h]
  have h' := Nat.mul_le_mul_left new hm
  simpa [Nat.mul_comm] using h'

theorem successiveIndexDrop (a b c : Nat) (hab : 2*b≤a) (hbc : 2*c≤b) :
    4*c≤a := by omega

theorem rankPhaseSum (m l : Nat) (h : 1≤m) : m*l ≤ m*m*l := by
  have hm : m ≤ m*m := by
    simpa using Nat.mul_le_mul_left m h
  exact Nat.mul_le_mul_right l hm

#print axioms stableWitness
#print axioms failedTranscriptNoRepeat
#print axioms finiteClassBound
#print axioms indexDrop
#print axioms successiveIndexDrop
#print axioms rankPhaseSum
end R2033
