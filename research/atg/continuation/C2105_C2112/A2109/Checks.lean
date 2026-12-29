import Std
namespace A2109
theorem kernel_constraints_complete {V : Type} (zero : V) (add : V → V → V)
 (eval : V → Bool) (R S K : V → Prop)
 (additive : ∀ a b, eval (add a b) = Bool.xor (eval a) (eval b))
 (decomp : ∀ k, K k → ∃ r s, R r ∧ S s ∧ k = add r s)
 (edge : ∀ r, R r → eval r = false)
 (defect : ∀ s, S s → eval s = false) :
 ∀ k, K k → eval k = false := by
  intro k hk
  obtain ⟨r,s,hr,hs,eq⟩ := decomp k hk
  rw [eq,additive,edge r hr,defect s hs]
  rfl
theorem xor_pair_recover (a b t : Bool) (h : Bool.xor a b = t) :
 Bool.xor t a = b := by
 cases a <;> cases b <;> cases t <;> simp_all [Bool.xor]
theorem candidate_convolution {V : Type} (op : V → V → V)
 (P Q : V → Prop) (t : V) :
 (∃ p q, P p ∧ Q q ∧ op p q = t) ↔
 (∃ p, P p ∧ ∃ q, Q q ∧ op p q = t) := by
  constructor
  · intro h
    obtain ⟨p,q,hp,hq,he⟩ := h
    exact ⟨p,hp,q,hq,he⟩
  · intro h
    obtain ⟨p,hp,q,hq,he⟩ := h
    exact ⟨p,q,hp,hq,he⟩
theorem relaxation_no (orig lift : A → Prop)
 (embed : ∀ a, orig a → lift a) (h : ¬∃ a, lift a) : ¬∃ a, orig a := by
  intro ho
  obtain ⟨a,ha⟩ := ho
  exact h ⟨a,embed a ha⟩
theorem local_cost {W : Type} (cost : W → Nat) (left right : W)
 (k : Nat) (hl : cost left ≤ k) (hr : cost right ≤ k) :
 max (cost left) (cost right) ≤ k := by omega
#print axioms kernel_constraints_complete
#print axioms xor_pair_recover
#print axioms candidate_convolution
#print axioms relaxation_no
#print axioms local_cost
end A2109
