import Std
namespace L1794

theorem complementUnsat (F G T FalseDisj : Prop)
    (map : F → G) (merge : G ∧ FalseDisj → False) (fi : FalseDisj) : ¬ F := by
  intro hf
  exact merge ⟨map hf,fi⟩

theorem teacherRoute (Correct FalseDisj B : Prop)
    (out : Correct ∨ FalseDisj) (reply : FalseDisj → B) : Correct ∨ B := by
  cases out with
  | inl h => exact Or.inl h
  | inr h => exact Or.inr (reply h)

theorem unionEscape (AcceptX UnionAccept : Prop)
    (embed : AcceptX → UnionAccept) (hard : ¬ UnionAccept) : ¬ AcceptX :=
  fun a => hard (embed a)

theorem unionAll (X : Type) (A : X → Prop) (U : Prop)
    (e : ∀ x, A x → U) (h : ¬ U) : ∀ x, ¬ A x :=
  fun x a => h (e x a)

theorem recordBudget (old wrap cap : Nat) (hw : old ≤ wrap) (hc : wrap ≤ cap) : old ≤ cap :=
  Nat.le_trans hw hc

#print axioms complementUnsat
#print axioms teacherRoute
#print axioms unionEscape
#print axioms unionAll
#print axioms recordBudget
end L1794
