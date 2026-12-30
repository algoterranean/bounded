import Std
namespace L1818

theorem intersect (n : Nat) (C : (Fin n → Bool) → Prop)
    (monoC : ∀ a b, (∀ i, a i = true → b i = true) → C a → C b)
    (v d : Fin n → Bool) (hv : C v) (hd : ¬ C (fun i => !d i)) :
    ∃ i, v i = true ∧ d i = true := by
  classical
  apply Classical.byContradiction
  intro h
  apply hd
  apply monoC v (fun i => !d i) _ hv
  intro i hi
  cases hdi : d i
  · simp [hdi]
  · exact False.elim (h ⟨i, hi, hdi⟩)

theorem dualAnd (a b : Bool) : (!(a && b)) = ((!a) || (!b)) := by cases a <;> cases b <;> decide

theorem dualOr (a b : Bool) : (!(a || b)) = ((!a) && (!b)) := by cases a <;> cases b <;> decide

theorem dualMask (C : (Fin n → Bool) → Bool) (d : Fin n → Bool)
    (D : (Fin n → Bool) → Bool) (h : ∀ a, D a = !(C (fun i => !a i)))
    (hc : C (fun i => !d i) = false) : D d = true := by simp [h, hc]

theorem receiptLift (Pos Token Readout : Prop) (map : Pos → Token) (build : Token → Readout) (h : Pos) : Readout := build (map h)

#print axioms intersect
#print axioms dualAnd
#print axioms dualOr
#print axioms dualMask
#print axioms receiptLift
end L1818
