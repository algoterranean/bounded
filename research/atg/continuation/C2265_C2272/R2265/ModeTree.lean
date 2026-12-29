import Std
namespace R2265

theorem exact_residue_support (count modulus : Nat) (h : count<modulus) :
    count%modulus ≠ 0 ↔ count≠0 := by rw [Nat.mod_eq_of_lt h]

theorem product_bit_bound (a b x y : Nat) (hx:x≤2^a) (hy:y≤2^b) :
    x*y≤2^(a+b) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul hx hy

theorem positive_precision (B count modulus : Nat)
    (hc:count≤2^B) (hm:2^B<modulus) :
    count%modulus≠0 ↔ count≠0 := exact_residue_support count modulus (by omega)

def agrees {α β : Type} (u v : α→β) (S : α→Prop) : Prop :=
  ∀ x, S x → u x=v x

theorem agreement_trans {α β : Type} (u v w:α→β) (S T : α→Prop)
    (h:agrees u v S) (g:agrees v w T) :
    agrees u w (fun x=>S x ∧ T x) := by
  intro x hx
  exact (h x hx.1).trans (g x hx.2)

-- A single mode coordinate occurs along the whole connecting path.
-- Edges agree there, so endpoints agree; tree decomposition/scope
-- hypotheses identify this path for each actual shared coordinate.
inductive Joined {β:Type} : β → List β → β → Prop
| nil (x:β) : Joined x [] x
| cons {x a b : β} {L:List β} (h:x=a) (t:Joined a L b) : Joined x (a::L) b

theorem joined_eq {β:Type} {x y:β}{L:List β} (h:Joined x L y) : x=y := by
  induction h with
  | nil=>rfl
  | cons h t ih=>exact h.trans ih

theorem union_mode_unique {α β:Type} (f g:α→β)
    (S T:α→Prop) (cover:∀x,S x∨T x)
    (h:agrees f g S) (k:agrees f g T) : f=g := by
  funext x
  rcases cover x with p|q
  · exact h x p
  · exact k x q

theorem shared_bit_two_branches (a b c d : Nat) :
  (a+b)*(c+d) = (a*c+b*d)+(a*d+b*c) := by
  simp only [Nat.add_mul,Nat.mul_add]
  omega

theorem or_block_cancellation (b : Nat) (hb:0<b) : 3^b%3=0 := by
  cases b with
  | zero=>omega
  | succ b=>simp [Nat.pow_succ,Nat.mul_comm]

#print axioms exact_residue_support
#print axioms product_bit_bound
#print axioms positive_precision
#print axioms agreement_trans
#print axioms joined_eq
#print axioms union_mode_unique
#print axioms shared_bit_two_branches
#print axioms or_block_cancellation
end R2265
