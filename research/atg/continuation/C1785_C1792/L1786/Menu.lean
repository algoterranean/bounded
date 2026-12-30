import Std
namespace L1786

theorem jointProjection (P H A : Prop) (h : P → H) (proj : H → A) (hp : P) : A := proj (h hp)

theorem allReplies (B : Nat → Prop) (r : Nat) (pass : ∀ i < r, B i)
    (kpt : ¬ (∀ i < r, B i)) : False := kpt pass

theorem noShort (Short Accept : Prop) (good : Accept → Short → False) (a : Accept) : ¬ Short :=
  fun s => good a s

theorem closedReply (Pos Neg B : Prop) (cover : Pos ∨ Neg) (hp : Pos → B) (hn : Neg → B) : B :=
  cover.elim hp hn

theorem checkedBudget (len bound cap : Nat) (hl : len ≤ bound) (hb : bound ≤ cap) : len ≤ cap :=
  Nat.le_trans hl hb

#print axioms jointProjection
#print axioms allReplies
#print axioms noShort
#print axioms closedReply
#print axioms checkedBudget
end L1786
