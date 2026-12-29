import Std
namespace L2318
-- Logical weakening preserves the universal winning certificate.
theorem insert_irrelevant_query {E Z : Type} (D : E → Z → Prop)
    (A : E → Z → Prop) (old : ∀ e z, D e z) :
    ∀ e z, A e z ∨ D e z :=
  fun e z => Or.inr (old e z)

theorem insert_ignored_history {E Z R : Type}
    (D : E → Z → Prop) (A : E → R → Prop)
    (old : ∀ e z, D e z) :
    ∀ e r z, A e r ∨ D e z :=
  fun e _ z => Or.inr (old e z)

-- On a literal singleton witness row, one rectangle cannot contain
-- two distinct diagonal points without containing an invalid crossed pair.
theorem diagonal_rect {T : Type} (left right : T → Prop)
    (valid : ∀ x y, left x → right y → x = y)
    (x y : T) (hx : left x ∧ right x) (hy : left y ∧ right y) :
    x = y :=
  valid x y hx.1 hy.2

theorem metadata_activation {Code Word Row : Type}
    (make : Word → Code) (decode : Code → Word) (forced : Word → Row)
    (Val : Row → Word → Prop)
    (hdec : ∀ x, decode (make x) = x)
    (hval : ∀ x y, Val (forced x) y ↔ x = y)
    (x y : Word) :
    Val (forced (decode (make x))) y ↔ x = y := by rw [hdec,hval]

theorem one_more_query_keeps_fixed_count (k : Nat) :
    k < k+1 := Nat.lt_succ_self k

-- Protocol rectangle count = at most 2^c genuine chosen labels.
theorem proof_protocol_fit (c b M k : Nat)
    (hLeaves : k ≤ 2^c) (hFit : 2^c*(2*b+2) ≤ M) :
    k*(2*b+2) ≤ M :=
  Nat.le_trans (Nat.mul_le_mul_right _ hLeaves) hFit

theorem arithmetic_defect_bound (N r d : Nat) (h : N ≤ r+d) :
    N-r ≤ d := by omega

#print axioms insert_irrelevant_query
#print axioms insert_ignored_history
#print axioms diagonal_rect
#print axioms metadata_activation
#print axioms one_more_query_keeps_fixed_count
#print axioms proof_protocol_fit
#print axioms arithmetic_defect_bound
end L2318
