/-!
L1032: purely algebraic contradiction once a diagonal raw generator has
the advertised relative degree and selected side. This does NOT formalize
the ordinary recursion theorem, the clocked wrapper, the c.e. learner,
actual P guards, or existence of a local coatom.
-/
namespace CoatomDiagonal

universe u
variable {D : Type u}

inductive Side where
  | lower
  | upper

def Resolves (le : D → D → Prop) (join : D → D → D)
    (A B F : D) : Side → Prop
  | .lower => le F B
  | .upper => le A (join B F)

theorem incompatible_sides
    {le : D → D → Prop} {join : D → D → D} {A B F : D}
    (trans : ∀ {x y z}, le x y → le y z → le x z)
    (joinLUB : ∀ {x y z}, le x z → le y z → le (join x y) z)
    (reflB : le B B) (hard : ¬ le A B)
    (lower : Resolves le join A B F .lower)
    (upper : Resolves le join A B F .upper) : False := by
  exact hard (trans upper (joinLUB reflB lower))

/-- A lower prediction is contradicted by the diagonal F≡A;
    an upper prediction by the diagonal F≈true, hence F≤B. -/
theorem diagonal_contradiction
    {le : D → D → Prop} {join : D → D → D} {A B F : D}
    (trans : ∀ {x y z}, le x y → le y z → le x z)
    (joinLUB : ∀ {x y z}, le x z → le y z → le (join x y) z)
    (reflB : le B B) (hard : ¬ le A B)
    (side : Side) (selected : Resolves le join A B F side)
    (diagLower : side = .lower → le A F)
    (diagUpper : side = .upper → le F B) : False := by
  cases side with
  | lower =>
    exact hard (trans (diagLower rfl) selected)
  | upper =>
    exact hard (trans selected (joinLUB reflB (diagUpper rfl)))

/-- If neither coatom clause can hold, the genuine join lies strictly
    between B and A, assuming the supplied witness-degree lattice maps. -/
theorem strict_intermediate
    {le : D → D → Prop} {join : D → D → D} {A B F : D}
    (trans : ∀ {x y z}, le x y → le y z → le x z)
    (joinLUB : ∀ {x y z}, le x z → le y z → le (join x y) z)
    (joinLeft : ∀ x y, le x (join x y))
    (joinRight : ∀ x y, le y (join x y))
    (Bbelow : le B A) (Fbelow : le F A)
    (notLower : ¬ Resolves le join A B F .lower)
    (notUpper : ¬ Resolves le join A B F .upper) :
    (le B (join B F) ∧ ¬ le (join B F) B) ∧
    (le (join B F) A ∧ ¬ le A (join B F)) := by
  refine ⟨⟨joinLeft B F, ?_⟩, ⟨joinLUB Bbelow Fbelow, notUpper⟩⟩
  intro backward
  exact notLower (trans (joinRight B F) backward)

#print axioms incompatible_sides
#print axioms diagonal_contradiction
#print axioms strict_intermediate

end CoatomDiagonal
