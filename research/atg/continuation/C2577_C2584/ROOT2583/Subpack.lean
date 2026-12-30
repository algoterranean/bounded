import Std
namespace Subpack2583
/-- Aggregation chooses positive priority; overlapping disagreeing
subpacks need not be coherently negative on marked rows. -/
theorem aggregate_missing_covered {I P : Type} (pos neg : P→I→Prop)
    (cover : ∀ i, ∃ p, pos p i ∨ neg p i) :
    ∀ i, (¬∃p, pos p i) → ∃p, neg p i := by
  intro i h
  obtain ⟨p,hp⟩:=cover i
  rcases hp with hp|hn
  · exact False.elim (h ⟨p,hp⟩)
  · exact ⟨p,hn⟩

/-- Exact direction needed for relative conflict safety: actual witness
of the combined residual projects to one omitted row, then lifts into
a verified negative subpack residual. The actual polynomial witness
transports, not simple Boolean rank, are premises of this kernel. -/
theorem aggregate_conflict {I P W W' : Type}
    (mark : I→Prop) (rowVal : I→W→Prop)
    (neg : P→I→Prop) (oldVal : P→W'→Prop)
    (oldAccepted : P→Prop)
    (covered : ∀ i, ¬mark i → ∃p, neg p i ∧ oldAccepted p)
    (lift : ∀ p i w, neg p i → rowVal i w → ∃u, oldVal p u)
    (bad : ∃i, ¬mark i ∧ ∃w, rowVal i w) :
    ∃p u, oldAccepted p ∧ oldVal p u := by
  obtain ⟨i,hi,w,hw⟩:=bad
  obtain ⟨p,hn,ha⟩:=covered i hi
  obtain ⟨u,hu⟩:=lift p i w hn hw
  exact ⟨p,u,ha,hu⟩

/-- Probability failure budgets on row inclusion, in common scaled
integer units; actual independent amplification/union bound external. -/
theorem row_union_budget (denom bad : Nat) (counts : List Nat)
    (h : bad≤counts.sum) (margin : 2*counts.sum≤denom) :
    2*bad≤denom := by omega

#print axioms aggregate_missing_covered
#print axioms aggregate_conflict
#print axioms row_union_budget
end Subpack2583
