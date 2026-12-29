import Std
namespace A1933

theorem forcedNeg (positive negative min : Prop)
    (safe : negative → ¬ positive) (minPos : min → positive) (hn : negative) : ¬ min :=
  fun hm => safe hn (minPos hm)

theorem forcedMin (positive negative : Prop) (safe : negative → ¬ positive)
    (hp : positive) : ¬ negative := fun hn => safe hn hp

theorem forcedPivot (r i : Nat) (noEarlier : ¬ i < r) (noLater : ¬ r < i) : i = r := by omega

theorem transcriptBound (m t b leaves success : Nat)
    (h₁ : leaves ≤ 2^b) (h₂ : success ≤ leaves * 2^(m-t)) :
    success ≤ 2^b * 2^(m-t) :=
  Nat.le_trans h₂ (Nat.mul_le_mul_right _ h₁)

theorem conflictCode {D C : Type} (code : D → C) (conflict : D → D → Prop)
    (settle : ∀ a b, code a = code b → ¬ conflict a b)
    (a b : D) (hc : conflict a b) : code a ≠ code b :=
  fun h => settle a b h hc

#print axioms forcedNeg
#print axioms forcedPivot
#print axioms transcriptBound
#print axioms conflictCode
end A1933
