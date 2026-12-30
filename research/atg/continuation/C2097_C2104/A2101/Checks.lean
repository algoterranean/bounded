import Std
namespace A2101
theorem crossing_cancel (a b x : Bool) :
 Bool.xor (Bool.and a x) (Bool.and b x) =
 Bool.and (Bool.xor a b) x := by
 cases a <;> cases b <;> cases x <;> decide
theorem image_of_relation_split {N I : Type}
 (addN : N → N → N) (addI : I → I → I)
 (p : N → I) (R E S : N → Prop)
 (additive : ∀ a b, p (addN a b) = addI (p a) (p b))
 (split : ∀ x, S x → ∃ r e, R r ∧ E e ∧ x = addN r e)
 (x : N) (hx : S x) :
 ∃ r e, R r ∧ E e ∧ p x = addI (p r) (p e) := by
  obtain ⟨r,e,hr,he,h⟩ := split x hx
  exact ⟨r,e,hr,he,by rw [h,additive]⟩
theorem common_vector_cancels {V : Type}
 (op : V → V → V) (zero : V) (cancel : ∀ x, op x x = zero)
 (A B : V → Prop) (x : V) (ha : A x) (hb : B x) :
 ∃ a b, A a ∧ B b ∧ op a b = zero ∧ a = x := by
  exact ⟨x,x,ha,hb,cancel x,rfl⟩
theorem additive_width (h w opt gap : Nat)
 (lower : h ≤ opt) (upper : w ≤ h+gap) : w ≤ opt+gap := by
  exact Nat.le_trans upper (Nat.add_le_add_right lower gap)
theorem zero_defect_optimal (h w opt gap : Nat)
 (lower : h ≤ opt) (feas : opt ≤ w)
 (upper : w ≤ h+gap) (exactGap : gap = 0) : w = opt := by omega
theorem defect_split (d a b e : Nat) (h : d = a+b+e) :
 e ≤ d ∧ (d=0 → a=0 ∧ b=0 ∧ e=0) := by omega
#print axioms crossing_cancel
#print axioms image_of_relation_split
#print axioms common_vector_cancels
#print axioms additive_width
#print axioms zero_defect_optimal
#print axioms defect_split
end A2101
