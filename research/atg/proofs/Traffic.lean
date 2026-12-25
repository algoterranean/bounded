import Std

namespace TrackA.Traffic

-- PI-125. The two cut orientations lose no cell on a reversal.
theorem cutRight (x y a i : Nat) (step : x < y)
    (cut : x ≤ a ∧ a ≤ x+1) :
    (¬ (i < a ↔ i < y)) ↔ (x ≤ i ∧ i < y ∧ a ≤ i) := by
  omega

theorem cutLeft (x y a i : Nat) (step : y < x)
    (cut : x ≤ a ∧ a ≤ x+1) :
    (¬ (i < a ↔ i < y+1)) ↔ (y < i ∧ i ≤ x ∧ i < a) := by
  omega

-- PI-126. Work event at the end of a signed run of r cursor moves.
theorem paid (v₀ x₀ v₁ x₁ r B : Int)
    (initial : v₀ ≤ x₀) (moves : x₁ = x₀ + r)
    (final : v₁ - x₁ = B - 1) :
    r ≤ v₁ - v₀ - B + 1 := by
  omega

-- PI-127. Merge times for two children of width w.
theorem join (l w : Nat) (pos : 0 < w) :
    l+2*(w-1)+2*w = l+2*(2*w-1) ∧
    l+w+2*(w-1)+w = l+2*(2*w-1) := by
  omega

-- PI-128. The same minimizing value excludes a cheaper repair.
theorem price (s j u d r value : Nat)
    (same : value = s*j^r)
    (lower : value ≤ u*d^r)
    (repair : u*d^r < s*j^r) : False := by
  omega

-- PI-130. A separated pair cannot be a common profile.
theorem fresh {α β : Type} (finger : α → β) (stored : α → α → Prop)
    (sep : ∀ x y, stored x y → finger x ≠ finger y)
    (x y : α) (aligned : finger x = finger y) : ¬stored x y :=
  fun h => sep x y h aligned

end TrackA.Traffic

#print axioms TrackA.Traffic.cutRight
#print axioms TrackA.Traffic.cutLeft
#print axioms TrackA.Traffic.paid
#print axioms TrackA.Traffic.join
#print axioms TrackA.Traffic.price
#print axioms TrackA.Traffic.fresh
