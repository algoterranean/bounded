import Std
/- Arithmetic fragments only. Durations and step counts in ordinary updates. -/
namespace ATGRestore

theorem crossings (D U R K : Nat) (one : U ≤ 3*K) (rest : 3*D ≤ R+2*U)
    (late : 1000*K ≤ R+1) : 3000*D ≤ 1006*R+2000 := by omega

theorem leftDistance (D A R : Nat) (h : D ≤ A) (i : D ≤ R) :
    2*D ≤ A+R := by omega

theorem margins (L w : Nat) (h : 100000 ≤ L) (i : 100*w ≤ 7*L+2000) :
    (w+2)*10000 ≤ 88*8*L ∧ (w+2)*1006*1000 ≤ 8*9000*L := by omega

theorem restore (T E U H y : Nat)
    (epoch : 100000*E ≤ 99003*T + 100000*y + 10000000*H)
    (rewind : 100000*U ≤ 880*T + 500000*H) :
    10000*(E+U) ≤ 9999*T + 10000*(500*H+y) := by omega

theorem trial (s t pH y N cost q gap : Nat)
    (bound : 100*cost + 9*s ≤ 100*t+400000*pH+100*y)
    (output : y ≤ N)
    (budget : 100*t + 400000*pH + 100*N + 100*gap ≤ 100*q + 9*s) :
    cost + gap ≤ q := by omega

theorem packet (t u p r v : Nat) (time : t ≤ u) (printRate : r+t ≤ p+u)
    (h : p ≤ v) (i : r ≤ v) :
    t + max 1 (v-p) ≤ u + max 1 (v-r) := by omega

#print axioms crossings
#print axioms leftDistance
#print axioms margins
#print axioms restore
#print axioms trial
#print axioms packet
end ATGRestore
