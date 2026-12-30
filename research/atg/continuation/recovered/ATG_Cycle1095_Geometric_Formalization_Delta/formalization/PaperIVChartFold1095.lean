import Lean
namespace ATG.ChartFold1095
def bxor (a b:Bool) : Bool := a != b
theorem or_three_gate (a b:Bool) : bxor (bxor a b) (a && b) = (a || b) := by
  cases a <;> cases b <;> decide
theorem and_mask (a b edge:Bool) : (a && (if edge then b else true)) = (a && (!edge || b)) := by
  cases a <;> cases b <;> cases edge <;> decide
theorem or_mask (a b edge:Bool) : (a || (if edge then b else false)) = (a || (edge && b)) := by
  cases a <;> cases b <;> cases edge <;> decide
def foldAnd (edge val:Nat→Bool) : Nat→Bool
  | 0 => true
  | a+1 => foldAnd edge val a && (!edge a || val a)
def foldOr (edge val:Nat→Bool) : Nat→Bool
  | 0 => false
  | a+1 => foldOr edge val a || (edge a && val a)
theorem fold_and_exact (edge val:Nat→Bool) (k:Nat) :
    foldAnd edge val k = true ↔ ∀ u<k, edge u=true → val u=true := by
  induction k with
  | zero => simp [foldAnd]
  | succ k ih =>
    rw [foldAnd]
    constructor
    · intro h u hu he
      have hh:=Bool.and_eq_true_iff.mp h
      by_cases hk:u<k
      · exact ih.mp hh.1 u hk he
      · have hEq:u=k:=by omega
        subst u
        simpa [he] using hh.2
    · intro h
      apply Bool.and_eq_true_iff.mpr
      refine ⟨ih.mpr (fun u hu he=>h u (by omega) he),?_⟩
      cases he:edge k with
      | false => simp
      | true => simp [h k (by omega) he]
theorem fold_or_exact (edge val:Nat→Bool) (k:Nat) :
    foldOr edge val k = true ↔ ∃ u<k, edge u=true ∧ val u=true := by
  induction k with
  | zero => simp [foldOr]
  | succ k ih =>
    rw [foldOr]
    constructor
    · intro h
      rcases Bool.or_eq_true_iff.mp h with h|h
      · obtain ⟨u,hu,he,hv⟩:=ih.mp h
        exact ⟨u,by omega,he,hv⟩
      · exact ⟨k,by omega,(Bool.and_eq_true_iff.mp h).1,(Bool.and_eq_true_iff.mp h).2⟩
    · rintro ⟨u,hu,he,hv⟩
      apply Bool.or_eq_true_iff.mpr
      by_cases hk:u<k
      · exact Or.inl (ih.mpr ⟨u,hk,he,hv⟩)
      · have hEq:u=k:=by omega
        subst u
        exact Or.inr (Bool.and_eq_true_iff.mpr ⟨he,hv⟩)
#print axioms or_three_gate
#print axioms and_mask
#print axioms or_mask
#print axioms fold_and_exact
#print axioms fold_or_exact
end ATG.ChartFold1095
