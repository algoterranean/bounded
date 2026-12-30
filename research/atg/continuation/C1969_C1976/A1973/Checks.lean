import Std
namespace A1973

theorem compEval (x : Bool) : x || (!x) = true := by cases x <;> decide
theorem resolveTruth (c d x : Bool)
    (h₁ : c || x = true) (h₂ : d || !x = true) : c || d = true := by
  cases c <;> cases d <;> cases x <;> simp_all

theorem guardProject {α ι : Type} (source : α → Prop) (target : ι → α → Prop)
    (proof : ∀ w, source w → ¬ (∀ i, ¬ target i w)) (w : α) (hw : source w) :
    ∃ i, target i w :=
  Classical.byContradiction (fun h => proof w hw (fun i hi => h ⟨i,hi⟩))

theorem ordinalDAG (parent next leaf : Nat) (h₁ : next < parent) (h₂ : leaf < next) : leaf < parent :=
  Nat.lt_trans h₂ h₁
theorem capPreserve (hist compiled paid K : Nat)
    (h : hist ≤ compiled^K) (hc : compiled ≤ paid) : hist ≤ paid^K :=
  Nat.le_trans h (Nat.pow_le_pow_left hc K)

#print axioms resolveTruth
#print axioms guardProject
#print axioms capPreserve
end A1973
