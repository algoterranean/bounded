import Std
namespace A2117
theorem merge_identity (d x y z c : Bool) :
 (d && z) = Bool.xor (z && (d && x))
 (Bool.xor (d && z && !x && c)
 (Bool.xor (z && !x && d && Bool.xor c y) (d && z && !x && !y))) := by
 cases d <;> cases x <;> cases y <;> cases z <;> cases c <;> decide
theorem cofactor_difference (a b z c : Bool) :
 Bool.xor (if z then b else a) (if c then b else a) =
 ((Bool.xor z c) && Bool.xor a b) := by
 cases a <;> cases b <;> cases z <;> cases c <;> decide
theorem supported_pair_no_invalid {V : Type} (add : V → V → V)
 (P Q T : V → Prop) (h : ∀ a b, P a → Q b → T (add a b))
 (a b : V) (hp : P a) (hq : Q b) : ¬ ¬ T (add a b) := by
 intro hn
 exact hn (h a b hp hq)
theorem union_no_uncovered {A V : Type} (P : A → V → Prop)
 (T : V → Prop) (h : ∀ a v, P a v → T v)
 (a : A) (v : V) (hn : ¬ T v) : ¬ P a v := by
 intro hp
 exact hn (h a v hp)
theorem split_output (f d u : Bool) :
 (f && d) = Bool.xor (f && d && u) (f && d && !u) := by
 cases f <;> cases d <;> cases u <;> decide
#print axioms merge_identity
#print axioms cofactor_difference
#print axioms supported_pair_no_invalid
#print axioms union_no_uncovered
#print axioms split_output
end A2117
