import Std
namespace TrackA

-- Selected local implications only.
theorem one_missing (f τ : Nat → Nat)
    (gap : ∀ i n, τ (i+1) ≤ n+1 → τ i ≤ f n)
    (mono : ∀ i j, i ≤ j → τ i ≤ τ j) (n i j : Nat)
    (mi : f n < τ i) (mj : f n < τ j)
    (ri : τ i ≤ n+1) (rj : τ j ≤ n+1) : i = j := by
  by_cases h : i < j
  · have p := gap i n (Nat.le_trans (mono (i+1) j h) rj)
    omega
  by_cases h' : j < i
  · have p := gap j n (Nat.le_trans (mono (j+1) i h') ri)
    omega
  omega

-- Token ordinals start at one.
theorem token_grid (s len t : Nat) (wide : t < len)
    (block : Nat) (low : block*t ≤ s) (high : s < (block+1)*t) :
    s < (block+1)*t ∧ (block+1)*t ≤ s+len := by
  rw [Nat.add_mul, Nat.one_mul] at high ⊢
  omega

-- A changed physical target implies a change of prescription or recomputed target.
theorem monitor_change {X P Y : Type} (pres : X → P) (target : X → P → Y)
    (x flipped : X)
    (change : target x (pres x) ≠ target flipped (pres x)) :
    (pres x, target x (pres x)) ≠ (pres flipped, target flipped (pres flipped)) := by
  intro h
  have a : pres x = pres flipped := congrArg Prod.fst h
  have b : target x (pres x) = target flipped (pres flipped) := congrArg Prod.snd h
  rw [← a] at b
  exact change b

#print axioms one_missing
#print axioms token_grid
#print axioms monitor_change
end TrackA
