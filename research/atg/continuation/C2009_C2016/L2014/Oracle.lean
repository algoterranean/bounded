import Std

theorem unionBound (a b q D : Nat) (h1 : a≤q) (h2 : b≤D) :
    a*b≤q*D := Nat.mul_le_mul h1 h2

theorem touchedBound (q t : Nat) (hq : q<t) : q+1≤t :=
  Nat.succ_le_iff.mpr hq

theorem densityHit (trueCount pseudoCount err : Nat)
    (hd : err<trueCount) (hf : trueCount≤pseudoCount+err) :
    0<pseudoCount := by
  omega

theorem paddingClock (n A : Nat) (h : 4*n≤A) (x : Nat)
    (hx : x≤4*n) : x≤A := Nat.le_trans hx h

theorem candidateBound (descr runtime budget : Nat)
    (hd : descr≤budget) (hr : runtime≤budget) :
    descr≤budget ∧ runtime≤budget := ⟨hd,hr⟩

#print axioms unionBound
#print axioms touchedBound
#print axioms densityHit
#print axioms paddingClock
#print axioms candidateBound
