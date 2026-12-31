import Std
namespace A3246

/-- At a nonpassable query, the short-tag correct classifier and the
range-to-reply lift force a long tag outside the generator range. -/
theorem long_nonpassable {X Y V : Type} (tag : X → Y) (Q : X → V → Prop)
    (Short Long Range : Y → Prop)
    (gap : ∀ x, Short (tag x) ∨ Long (tag x))
    (shortPass : ∀ x, Short (tag x) → ∃ v, Q x v)
    (longRangePass : ∀ x, Long (tag x) → Range (tag x) → ∃ v, Q x v)
    (x : X) (fail : ¬ ∃ v, Q x v) : Long (tag x) ∧ ¬ Range (tag x) := by
  rcases gap x with h|h
  · exact (fail (shortPass x h)).elim
  · exact ⟨h, fun hr => fail (longRangePass x h hr)⟩

/-- The bounded-preimage NP projection of certified negative tags
is finite under immunity. Here finiteness is supplied as a length bound. -/
theorem forced_compression {X Y Z : Type} (tag : X → Y)
    (lx : X → Nat) (ly : Y → Nat) (lz : Z → Nat)
    (cert : X → Z → Prop) (d C : Nat)
    (bounded : ∀ b, (∃ x z, cert x z ∧ tag x=b ∧ lx x ≤ (ly b+2)^d ∧
                lz z ≤ (ly b+2)^d) → ly b ≤ C)
    (x : X) (z : Z) (hz : cert x z) (large : C < ly (tag x)) :
    (ly (tag x)+2)^d < lx x ∨ (ly (tag x)+2)^d < lz z := by
  by_cases hx : lx x ≤ (ly (tag x)+2)^d
  · by_cases hy : lz z ≤ (ly (tag x)+2)^d
    · have h := bounded (tag x) ⟨x,z,hz,rfl,hx,hy⟩
      omega
    · omega
  · omega

/-- Maximal passing prefix on an eventual tail: source tag image
of next query cannot be in range, because any range seed extends. -/
theorem maximal_prefix_no_range {N X Y : Type}
    (P Pnext : N → Prop) (reach : N → X → Prop)
    (tag : X → Y) (Range : Y → Prop)
    (extn : ∀ n x, P n → reach n x → Range (tag x) → Pnext n)
    (n : N) (x : X) (hp : P n) (hr : reach n x) (cut : ¬ Pnext n) :
    ¬ Range (tag x) := fun h => cut (extn n x hp hr h)

#print axioms long_nonpassable
#print axioms forced_compression
#print axioms maximal_prefix_no_range
end A3246
