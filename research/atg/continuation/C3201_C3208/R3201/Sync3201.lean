import Std
namespace Sync3201
def fold {A : Type} (flip : A→A) (pivot : A→Bool) (x:A) : A :=
  if pivot x then flip x else x
theorem folded_collision {A : Type} (flip:A→A) (pivot:A→Bool)
    (inv:∀x,flip (flip x)=x) (x y:A)
    (h:fold flip pivot x=fold flip pivot y) :
    x=y ∨ y=flip x := by
  unfold fold at h
  cases hx:pivot x <;> cases hy:pivot y <;> simp [hx,hy] at h
  · exact Or.inl h
  · exact Or.inr (by rw [h,inv])
  · exact Or.inr h.symm
  · exact Or.inl (by rw [←inv x,h,inv])
theorem permutation_collision {A : Type} (f flip:A→A) (pivot:A→Bool)
    (inj:Function.Injective f) (hf:∀x,flip (flip x)=x)
    (x y:A) (hne:x≠y) (hc:fold flip pivot (f x)=fold flip pivot (f y)) :
    f y=flip (f x) := by
  rcases folded_collision flip pivot hf (f x) (f y) hc with h|h
  · exact False.elim (hne (inj h))
  · exact h
/-- A changed bit in a signed digest uses an unopened Lamport half. -/
theorem differing_bit_unopened (a b:Bool) (h:a≠b) : b=(!a) := by
  cases a <;> cases b <;> simp_all
#print axioms folded_collision
#print axioms permutation_collision
#print axioms differing_bit_unopened
end Sync3201
