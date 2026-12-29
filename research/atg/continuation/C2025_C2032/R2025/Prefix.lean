import Std
namespace R2025

theorem firstBitRank (pfx tailOld tailNew place : Nat)
    (hOld : tailOld < place) :
    pfx+tailOld < pfx+place+tailNew := by omega

theorem progressionStep (rankOld rankNew count : Nat)
    (h : count ≤ rankOld) (hi : rankOld < rankNew) :
    count+1 ≤ rankNew := by omega

theorem progressionBound (count rank r : Nat)
    (h1 : count ≤ rank) (h2 : rank < 2^r) :
    count ≤ 2^r-1 := by omega

theorem projectionCongr {P S F : Type} (raw : P → S → F)
    (p : P) (a b : S) (h : a=b) : raw p a = raw p b := by rw [h]

theorem earlierUnchanged {F W : Type} (old new : F → Option W)
    (inserted f : F) (different : f ≠ inserted)
    (h : ∀ z, z ≠ inserted → old z=new z) : old f=new f := h f different

theorem missingKey {F : Type} (stored : F → Prop) (f : F)
    (h : ¬stored f) (noIfAbsent : ¬stored f → False) : False := noIfAbsent h

#print axioms firstBitRank
#print axioms progressionStep
#print axioms progressionBound
#print axioms projectionCongr
#print axioms earlierUnchanged
#print axioms missingKey
end R2025
