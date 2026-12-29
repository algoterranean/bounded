import Std
namespace A2373

theorem slot_old_hit {F W : Type} (raw : Nat → F) (valid : F → W → Prop)
    (i k : Nat) (same : raw k=raw i) (w : W)
    (wgood : valid (raw k) w) : valid (raw i) w := by
  rw [← same]
  exact wgood

theorem old_negative_safe {F W : Type} (valid : F → W → Prop)
    (F0 : F) (oldNo : ∀ w, ¬valid F0 w) (w : W) :
    ¬valid F0 w := oldNo w

theorem live_slot_disjoint {A B F : Type} (query : A → B → F)
    (invariant : ∀ a b c, query a b=query a c)
    (a : A) (b c : B) (f : F) (hit : query a b=f) :
    query a c=f := (invariant a c b).trans hit

theorem count_escape (N total : Nat) (h : N < total) : 0 < total-N := by omega

theorem cap_prefix (m i : Nat) (cost : Nat → Nat)
    (hi : i ≤ m) (bound : ∀ k≤m, cost k ≤ m) : cost i≤m :=
  bound i hi

theorem covered_record {F W : Type} (valid : F → W → Prop)
    (f : F) (yes : Bool) (w chosen : W)
    (pos : yes=true → valid f chosen)
    (neg : yes=false → ¬valid f w) :
    (yes=true ∧ valid f chosen) ∨ (yes=false ∧ ¬valid f w) := by
  cases h:yes
  · exact Or.inr ⟨rfl,neg h⟩
  · exact Or.inl ⟨rfl,pos h⟩

#print axioms slot_old_hit
#print axioms old_negative_safe
#print axioms live_slot_disjoint
#print axioms count_escape
#print axioms cap_prefix
#print axioms covered_record
end A2373
