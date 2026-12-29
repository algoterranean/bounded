import Std
namespace A2149
theorem correct_raw_syndrome (s : Bool) : Bool.xor s s = false := by
 cases s <;> decide
theorem affine_union_membership {A : Type} (P Q U : A → Prop)
 (exact : ∀ a, U a ↔ P a ∨ Q a) (x : A) (hx : U x) :
 P x ∨ Q x := (exact x).mp hx
theorem split_shift (a b k l : Bool) :
 Bool.xor (Bool.xor a k) (Bool.xor b l) =
 Bool.xor (Bool.xor a b) (Bool.xor k l) := by
 cases a <;> cases b <;> cases k <;> cases l <;> decide
theorem projected_pick {V Q : Type} (pi : V → Q) (P : V → Prop)
 (z : Q) (h : ∃ a, P a ∧ pi a = z) : ∃ a, pi a = z ∧ P a := by
 obtain ⟨a,hp,hq⟩ := h
 exact ⟨a,hq,hp⟩
theorem preserve_selected_union {I V : Type} (P : I → V → Prop)
 (add : V → V → V) (K : V → Prop)
 (h : ∀ i v k, P i v → K k → P i (add v k))
 (i : I) (v k : V) (hv : P i v) (hk : K k) :
 P i (add v k) := h i v k hv hk
#print axioms correct_raw_syndrome
#print axioms affine_union_membership
#print axioms split_shift
#print axioms projected_pick
#print axioms preserve_selected_union
end A2149
