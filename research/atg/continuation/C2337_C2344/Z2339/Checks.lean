import Init
namespace Z2339

theorem copyPrefix (m : Nat) : 1+m+1+m+1=2*m+3 := by omega
theorem clearSpare (L : Nat) : L+1+L+1=2*L+2 := by omega
theorem exactTail (p prep L B : Nat) :
    p+prep+(L+1+L+1)+B+1=p+prep+2*L+2+B+1 := by omega

theorem fixedProjection {A B : Type} (raw : A) (obs : A→Bool→B)
    (ya yb : Bool) (h : ya=yb) :
    obs raw ya = obs raw yb := by rw [h]

theorem stableWitnessProjection {R W B : Type} (f : R)
    (observer : R→Bool→W→B) (a b : Bool) (w v : W)
    (hs : a=b) (hw : w=v) : observer f a w=observer f b v := by rw [hs,hw]

theorem noToYesGain (tail newTail power : Nat) (h : tail<power) :
    tail<power+newTail := Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

#print axioms copyPrefix
#print axioms clearSpare
#print axioms exactTail
#print axioms fixedProjection
#print axioms stableWitnessProjection
#print axioms noToYesGain
end Z2339
