import Std
namespace A1997

theorem reachableStep {S A : Type} (reach next : S → Prop) (guard : S → A → Prop)
    (delta : S → A → S)
    (closure : ∀ s a, reach s → guard s a → next (delta s a))
    (s : S) (a : A) (hs : reach s) (ha : guard s a) : next (delta s a) :=
  closure s a hs ha

theorem excludeNext {S A : Type} (reach next : S → Prop) (guard : S → A → Prop)
    (delta : S → A → S)
    (closure : ∀ s a, reach s → guard s a → next (delta s a))
    (s v : S) (a : A) (hs : reach s) (ha : guard s a) (hv : ¬ next v) :
    delta s a ≠ v := fun h => hv (h ▸ closure s a hs ha)

theorem projectedStep {S P A : Type} (proj : S → P) (step : S → A → S)
    (localStep : P → A → P) (factor : ∀ s a, proj (step s a) = localStep (proj s) a)
    (s t : S) (a : A) (h : proj s = proj t) : proj (step s a) = proj (step t a) := by
  rw [factor, factor, h]

theorem finalEquality {S α : Type} (reach : S → Prop) (f g : S → α)
    (equiv : ∀ s, reach s → f s = g s) (s : S) (h : reach s) : f s = g s := equiv s h

theorem paidCap (history extent paid k : Nat) (h : history ≤ extent^k) (hp : extent ≤ paid) :
    history ≤ paid^k := Nat.le_trans h (Nat.pow_le_pow_left hp k)

#print axioms reachableStep
#print axioms excludeNext
#print axioms projectedStep
end A1997
