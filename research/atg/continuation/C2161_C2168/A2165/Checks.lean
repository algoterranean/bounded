import Std
namespace A2165
theorem fixed_guard_split (d p f : Bool) :
 (d && p) = Bool.xor (d && p && f) (d && p && !f) := by
 cases d <;> cases p <;> cases f <;> decide
theorem two_label_partition (d r a b : Bool) :
 (d && r) = Bool.xor
  (Bool.xor (d && r && a && b) (d && r && a && !b))
  (Bool.xor (d && r && !a && b) (d && r && !a && !b)) := by
 cases d <;> cases r <;> cases a <;> cases b <;> decide
theorem root_unit_completion (z : Bool) : Bool.xor (!z) z = true := by
 cases z <;> decide
theorem bad_pair_impossible {S : Type} (P Q T : S → Prop) (add : S → S → S)
 (h : ∀ a b, P a → Q b → T (add a b))
 (a b : S) (ha : P a) (hb : Q b) (bad : ¬ T (add a b)) : False :=
 bad (h a b ha hb)
theorem quotient_hull_transport {S : Type} (P Q : S → Prop) (f : S → S)
 (h : ∀ a, P a → Q (f a)) (a : S) (ha : P a) : Q (f a) := h a ha
#print axioms fixed_guard_split
#print axioms two_label_partition
#print axioms root_unit_completion
#print axioms bad_pair_impossible
#print axioms quotient_hull_transport
end A2165
