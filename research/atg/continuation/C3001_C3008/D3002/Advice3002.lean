import Std
namespace ATG.Advice3002

-- Abstract local recurrence including constants, unary and binary
-- gates. Only the checked, strictly smaller children are read.
theorem recurrence_unique (rank : X → Nat) (children : X → List X)
    (small : ∀ x y, y ∈ children x → rank y < rank x)
    (combine : X → List Bool → Bool) (f g : X → Bool)
    (hf : ∀ x, f x = combine x ((children x).map f))
    (hg : ∀ x, g x = combine x ((children x).map g)) :
    ∀ x, f x = g x := by
  have aux : ∀ n, ∀ x, rank x = n → f x = g x := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx
      rw [hf x, hg x]
      congr 1
      apply List.map_congr_left
      intro y hy
      exact ih (rank y) (hx ▸ small x y hy) y rfl
  intro x
  exact aux (rank x) x rfl

theorem finite_rank_unique (rank : X → Nat) (children : X → List X)
    (small : ∀ x y, y ∈ children x → rank y < rank x)
    (combine : X → List Bool → Bool) (f g : X → Bool) (bound : Nat)
    (hf : ∀ x, rank x ≤ bound → f x = combine x ((children x).map f))
    (hg : ∀ x, rank x ≤ bound → g x = combine x ((children x).map g)) :
    ∀ x, rank x ≤ bound → f x = g x := by
  have aux : ∀ n, ∀ x, rank x = n → n ≤ bound → f x = g x := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx hb
      have hxb : rank x ≤ bound := hx.symm ▸ hb
      rw [hf x hxb,hg x hxb]
      congr 1
      apply List.map_congr_left
      intro y hy
      have hlt := small x y hy
      exact ih (rank y) (hx ▸ hlt) y rfl (Nat.le_trans (Nat.le_of_lt hlt) hxb)
  intro x hx
  exact aux (rank x) x rfl hx

-- Prepending an ignored query cannot invalidate an actual finite
-- winning disjunction; no assertion that the added challenge is essential.
theorem prepend_win (old : Prop) (extra : Prop) (h : old) : extra ∨ old :=
  Or.inr h

#print axioms recurrence_unique
#print axioms finite_rank_unique
#print axioms prepend_win
end ATG.Advice3002
