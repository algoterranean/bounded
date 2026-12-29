import Std
namespace L2086

theorem even_nonzero_two (n k : Nat) (h : n = 2*k) (hp : 0<n) : 2≤n := by omega

theorem collision_blocks_sign {F K : Type} (color : F → K) (sgn : F → Bool)
    (plus minus : F) (same : color plus = color minus)
    (uniform : ∀ x y, color x = color y → sgn x = sgn y)
    (positive : sgn plus=true) (negative : sgn minus=false) : False := by
  have h := uniform plus minus same
  rw [positive,negative] at h
  contradiction

theorem guarded_collision {F W : Type} (Val : F → W → Prop)
    (yes : F → Prop) (plus minus : F) (w : W)
    (hv : Val plus w) (hn : ∀ w, ¬ Val minus w)
    (complete : ∀ f w, Val f w → yes f)
    (sound : ∀ f, yes f → ∃ w, Val f w)
    (same : yes plus → yes minus) : False := by
  obtain ⟨w',hw'⟩:= sound minus (same (complete plus w hv))
  exact hn w' hw'

theorem padding_disjoint {F : Type} (pair : Nat → Bool → F)
    (disjoint : ∀ a b s t, pair a s = pair b t → a=b)
    (i j : Nat) (hi : i≠j) (s t : Bool) : pair i s ≠ pair j t := by
  intro h
  exact hi (disjoint i j s t h)

theorem count_avoid (t blocked total : Nat) (hb : blocked≤t)
    (h : total=t+1) : blocked<total := by omega

theorem rank_threshold (r n : Nat) (h : r<n) : 0<n-r := by omega

#print axioms even_nonzero_two
#print axioms collision_blocks_sign
#print axioms guarded_collision
#print axioms padding_disjoint
#print axioms count_avoid
#print axioms rank_threshold
end L2086
