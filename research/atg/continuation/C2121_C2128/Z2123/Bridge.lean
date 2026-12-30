import Std
namespace Z2123
theorem xor_partner (a b c : Bool) (h : Bool.xor a b = c) :
    b = Bool.xor a c := by
  cases a <;> cases b <;> cases c <;> simp_all [Bool.xor]
theorem forced_partner {ι : Type} (a b c : ι → Bool)
    (h : ∀ i, Bool.xor (a i) (b i) = c i) :
    ∀ i, b i = Bool.xor (a i) (c i) := fun i => xor_partner _ _ _ (h i)
theorem merge_block {X : Type} (P Q : X → Prop) (s : X → Bool) (c : Bool)
    (h : ∀ x, s x = c → ¬ (P x ∧ Q x)) :
    ∀ x, P x → Q x → s x ≠ c :=
  fun x p q e => h x e ⟨p,q⟩
theorem transfer_guard (E F : Prop) (lift : E → F) (dead : ¬F) : ¬E :=
  fun e => dead (lift e)
theorem union_block {α : Type} (G : Prop) (H : α → Prop)
    (cover : G → ∃ a, H a) (dead : ∀ a, ¬H a) : ¬G :=
  fun h => let ⟨a,k⟩ := cover h; dead a k
theorem split_partition (G X : Prop) (d0 : ¬(G ∧ ¬X)) (d1 : ¬(G ∧ X)) : ¬G := by
  intro g
  by_cases x : X
  · exact d1 ⟨g,x⟩
  · exact d0 ⟨g,x⟩
#print axioms xor_partner
#print axioms forced_partner
#print axioms merge_block
#print axioms transfer_guard
#print axioms union_block
#print axioms split_partition
end Z2123
