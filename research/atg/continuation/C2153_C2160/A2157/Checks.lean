import Std
namespace A2157
theorem quotient_sum_label (a b x y : Bool) :
 Bool.xor (Bool.xor a b) (Bool.xor x y) =
 Bool.xor (Bool.xor a x) (Bool.xor b y) := by
 cases a <;> cases b <;> cases x <;> cases y <;> decide
theorem normalized_zero (a x : Bool) (h : Bool.xor a x = false) : a = x := by
 cases a <;> cases x <;> simp_all
theorem union_shift {V : Type} (add : V → V → V) (P K : V → Prop)
 (period : ∀ v k, P v → K k → P (add v k))
 (v k w : V) (hv : P v) (hk : K k) (h : add v k = w) : P w := by
 rw [← h]; exact period v k hv hk
theorem affine_hull_sum {V : Type} (add : V → V → V) (L M N : V → Prop)
 (h : ∀ l m, L l → M m → N (add l m))
 (l m : V) (hl : L l) (hm : M m) : N (add l m) := h l m hl hm
theorem guard_or_split (a b : Bool) : (a || b) = Bool.xor a (!a && b) := by
 cases a <;> cases b <;> decide
#print axioms quotient_sum_label
#print axioms normalized_zero
#print axioms union_shift
#print axioms affine_hull_sum
#print axioms guard_or_split
end A2157
