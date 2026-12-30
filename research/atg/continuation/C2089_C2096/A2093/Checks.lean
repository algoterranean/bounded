import Std
namespace A2093
theorem path_partition (u v : Bool) :
 Bool.xor (Bool.and v u) (Bool.and v (!u)) = v := by
 cases u <;> cases v <;> decide
theorem path_unroll_two (u0 u1 u2 l0 l1 : Bool)
 (h0 : u1 = Bool.xor (Bool.and u1 u0) l0)
 (h1 : u2 = Bool.xor (Bool.and u2 u1) l1) :
 u2 = Bool.xor l1 (Bool.xor (Bool.and u2 l0)
   (Bool.and (Bool.and u2 u1) u0)) := by
  revert h0 h1
  cases u0 <;> cases u1 <;> cases u2 <;> cases l0 <;> cases l1 <;> decide
theorem tree_partition (s a b : Bool) :
 Bool.xor (Bool.and s a)
  (Bool.xor (Bool.and (Bool.and s (!a)) b)
    (Bool.and (Bool.and s (!a)) (!b))) = s := by
 cases s <;> cases a <;> cases b <;> decide
theorem boundary_decomp {V : Type} (add : V → V → V)
 (invL : ∀ a b, add (add a b) b = a)
 (invR : ∀ a b, add (add a b) a = b)
 (A B O : V → Prop) (a b : V) (ha : A a) (hb : B b)
 (hx : O (add a b)) :
 (A a ∧ ∃ o b', O o ∧ B b' ∧ add o b' = a) ∧
 (B b ∧ ∃ o a', O o ∧ A a' ∧ add o a' = b) := by
  exact ⟨⟨ha,add a b,b,hx,hb,invL a b⟩,
         ⟨hb,add a b,a,hx,ha,invR a b⟩⟩
theorem boundary_factor_forces (δ L : Bool) :
 Bool.and (Bool.and δ (!L)) L = false := by
 cases δ <;> cases L <;> decide
theorem local_pair_sound {P Q : Type}
 (oldReach : P → Prop) (newReach : Q → Prop)
 (compat : P → Q → Prop)
 (extend : ∀ a b, oldReach a → compat a b → newReach b) :
 ∀ a b, oldReach a → ¬newReach b → ¬compat a b := by
  intro a b ha hb hc
  exact hb (extend a b ha hc)
#print axioms path_partition
#print axioms path_unroll_two
#print axioms tree_partition
#print axioms boundary_decomp
#print axioms boundary_factor_forces
#print axioms local_pair_sound
end A2093
