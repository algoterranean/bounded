import Std
namespace ROOT2119

def sep (target value : Bool) : Bool := if target then value else !value

theorem factor_self (a : Bool) : sep a a = true := by cases a <;> decide
theorem factor_other (a b : Bool) (h : a ≠ b) : sep a b = false := by
  cases a <;> cases b <;> simp_all [sep]

def prod (xs : List Bool) : Bool := xs.foldr Bool.and true

theorem product_true (xs : List Bool) (h : ∀ x ∈ xs, x = true) :
    prod xs = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a (by simp)
    have hxs : ∀ x ∈ xs, x = true := fun x hx => h x (by simp [hx])
    simp [prod, ha]
    exact ih hxs

theorem product_false (xs : List Bool) (h : false ∈ xs) : prod xs = false := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.mem_cons] at h
    rcases h with he | hr
    · subst a; rfl
    · have p := ih hr
      simp [prod] at p ⊢
      simp [p]

theorem pivot_xor (p fixed target : Bool) (h : Bool.xor fixed p = target) :
    p = Bool.xor target fixed := by
  cases p <;> cases fixed <;> cases target <;> simp_all [Bool.xor]

theorem hybrid_identity (n0 n1 n01 n11 : Int) :
    2*(n0-n01+n11)-(n0+n1) = (2*n11-n1)-(2*n01-n0) := by omega

theorem hybrid_discrepancy (d0 d1 η : Int)
    (h0 : -η ≤ d0 ∧ d0 ≤ η) (h1 : -η ≤ d1 ∧ d1 ≤ η) :
    -(2*η) ≤ d1-d0 ∧ d1-d0 ≤ 2*η := by omega

theorem source_lift_failure (forecast actual matching win : Prop)
    (lift : forecast → matching → actual) (noPass : win → ¬actual)
    (hw : win) (hm : matching) : ¬forecast :=
  fun hf => noPass hw (lift hf hm)

#print axioms factor_self
#print axioms factor_other
#print axioms product_true
#print axioms product_false
#print axioms pivot_xor
#print axioms hybrid_identity
#print axioms hybrid_discrepancy
#print axioms source_lift_failure
end ROOT2119
