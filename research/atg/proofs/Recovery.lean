import Std

-- Local arithmetic facts only. Times count completed updates.
namespace TrackA.Recovery

theorem safe (q t v p : Nat) (first : t < q)
    (fits : v ≤ p + (q - t)) : t + max 1 (v-p) ≤ q := by
  omega

theorem sealed (b a i : Nat) (hi : i < a+b) :
    i < a+2*b ∧ i+1 ≤ a+b := by
  omega

theorem reposition (d r : Nat) : min d r + 1 ≤ r + 1 := by omega

theorem rectangle (area misses m bound : Nat)
    (bias : area ≤ bound + 2*misses)
    (mean : 2*bound ≤ m + area) : area ≤ m + 4*misses := by
  omega

theorem packed (x b : Nat) :
    (99*(x+2*b))/100 - (99*x)/100 ≤ 2*b-b/50 := by
  omega

theorem exact (n h gain t : Nat)
    (late : t ≤ (n+h+2)*(n+h+2))
    (pays : 2*h*(n+2)+h*h ≤ gain) : t - gain ≤ (n+2)*(n+2) := by
  rw [Nat.two_mul] at pays
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm] at *
  omega

end TrackA.Recovery

#print axioms TrackA.Recovery.safe
#print axioms TrackA.Recovery.sealed
#print axioms TrackA.Recovery.reposition
#print axioms TrackA.Recovery.rectangle
#print axioms TrackA.Recovery.packed
#print axioms TrackA.Recovery.exact
