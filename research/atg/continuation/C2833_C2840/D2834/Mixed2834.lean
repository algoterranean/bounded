import PaperII
namespace D2834
open ATG.PaperII

/-- A raw Boolean one-hot triple names a genuine F3 symbol. Zero/one
indicator assignments are not the F3 ambient scalar domain. -/
def onehot (x : Fin 3) : Word := List.ofFn (fun j : Fin 3 => decide (j=x))
theorem onehot_exact (x j : Fin 3) :
    (onehot x)[j.val]? = some (decide (j=x)) := by
  have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hx with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> decide

def crossCover {V : Type} (side : V→Bool) (B : List V) (scope : List V) : Prop :=
  ∀ x ∈ scope, ∀ y ∈ scope, side x ≠ side y → x ∈ B ∨ y ∈ B

theorem residual_pure {V : Type} [DecidableEq V] (side : V→Bool)
    (B scope : List V) (h : crossCover side B scope) :
    ∀ x ∈ scope, ∀ y ∈ scope, x ∉ B → y ∉ B → side x = side y := by
  intro x hx y hy hn hm
  apply Classical.byContradiction
  intro he
  exact (h x hx y hy he).elim hn hm

/-- With same original variable incidence, actual literals see their
projected variable bit, no conversion of F3 element to one Boolean. -/
theorem lift_raw {f : CNF} {a : Word}
    (hlen : a.length = formulaWidth f)
    (h : ∀ c ∈ f, c.any (litTrue a) = true) :
    RawParser.verify (encodeCNF f) (a++[true]) = true := by
  have hh : semanticVerify f a = true := by
    simp only [semanticVerify,hlen,beq_self_eq_true,Bool.true_and]
    exact List.all_eq_true.mpr h
  exact (RawParser.verify_iff _ _).mpr ⟨a,rfl,f,rfl,hh⟩

theorem onehot_false_not_unique :
    ((onehot (1 : Fin 3))[0]? = some false) ∧
    ((onehot (2 : Fin 3))[0]? = some false) ∧ (1 : Fin 3) ≠ 2 := by decide

#print axioms onehot_exact
#print axioms residual_pure
#print axioms lift_raw
#print axioms onehot_false_not_unique
end D2834
