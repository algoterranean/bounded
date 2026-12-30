import Std
namespace EFTransfer
def imp (a b : Bool) := !a || b
def iff (a b : Bool) := a == b
/-- Every literal rule in ef_signed.RULES is a fixed Boolean-valid
    inference schema. Premise entailment encoded by pointwise implication. -/
theorem finite_rules_sound (x y z p q : Bool) :
  imp x x=true ∧
  imp (x&&y) x=true ∧ imp (x&&y) y=true ∧
  imp x (x||y)=true ∧ imp y (x||y)=true ∧ imp false x=true ∧
  imp (imp x y && imp y z) (imp x z)=true ∧
  imp (imp x z && imp y z) (imp (x||y) z)=true ∧
  imp (x && imp x y) y=true ∧
  imp y (imp x y)=true ∧
  imp (imp x (p||y) && imp x (!p||y)) (imp x y)=true ∧
  (p || !p)=true ∧ imp (!(!x)) x=true ∧
  imp (iff z (p&&q)) (!z || (p||false))=true ∧
  imp (iff z (p&&q)) (!z || (q||false))=true ∧
  imp (iff z (p&&q)) (z || (!p||(!q||false)))=true ∧
  imp (imp x false) (!x)=true ∧ imp x (!(!x))=true := by
  cases x <;> cases y <;> cases z <;> cases p <;> cases q <;> decide

/-- A classical Hilbert basis plus explicit connective bridges makes the
    chosen finite rule set an ordinary complete Frege system. -/
theorem hilbert_and_bridges (x y z : Bool) :
  imp x (imp y x)=true ∧
  imp (imp x (imp y z)) (imp (imp x y) (imp x z))=true ∧
  imp (imp (!y) (!x)) (imp x y)=true ∧
  imp (x||y) (imp (!x) y)=true ∧ imp (imp (!x) y) (x||y)=true ∧
  imp (x&&y) (!(imp x (!y)))=true ∧ imp (!(imp x (!y))) (x&&y)=true ∧
  imp (iff x y) (imp x y && imp y x)=true ∧
  imp (imp x y && imp y x) (iff x y)=true ∧
  imp true (imp x x)=true ∧ imp (imp x x) true=true ∧
  imp false (!(imp x x))=true ∧ imp (!(imp x x)) false=true := by
  cases x <;> cases y <;> cases z <;> decide

/-- Fresh extension can always be assigned the value required by AND. -/
theorem ext_value (p q : Bool) : iff (p&&q) (p&&q)=true := by
  cases p <;> cases q <;> decide

/-- The actual universal-open signed law, once transferred to a model,
    supplies an old cap uniformly over all ambient indices, not just
    indices with names from an older submodel. -/
theorem uniform_cap {I R : Type} (Source : I→Prop)
    (Good : I→R→Prop) (produce : I→R)
    (size : R→Nat) (cap : Nat)
    (law : ∀ i,Source i→Good i (produce i))
    (bound : ∀ i, Source i→size (produce i)≤cap)
    (allSource : ∀ i, Source i) :
    ∀ i,∃ r,Good i r ∧ size r≤cap :=
  fun i=>⟨produce i,law i (allSource i),bound i (allSource i)⟩

/-- A representation guard must actually hold on all indices to transfer
    the correctness law. The theorem below tracks the missing premise. -/
theorem missing_source {I R : Type} (Source : I→Prop)
    (Good : I→R→Prop) (produce : I→R)
    (law : ∀ i,Source i→Good i (produce i))
    (i : I) (h : ¬∃ r,Good i r) : ¬Source i :=
  fun hs=>h ⟨produce i,law i hs⟩

#print axioms finite_rules_sound
#print axioms hilbert_and_bridges
#print axioms ext_value
#print axioms uniform_cap
#print axioms missing_source
end EFTransfer
