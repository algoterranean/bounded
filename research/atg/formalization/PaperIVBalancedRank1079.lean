import PaperIVBalancedIndex1079
import PaperIVBalancedFinal1078

/-! Global finite rank-only witness extraction from the actual allocated,
indexed, deduplicated, homogeneous quadratic program. -/
namespace ATG.PaperIVBalanced1079
open PaperIVBalanced1078 PaperIVBalanced1077

abbrev indexedSystem {n k w : Nat} (G : Program n k) (candidate : Fin n→Wire n k)
    (candidateCost currentCost : Fin w→Wire n k) :=
  gateSystem (indexedRows G candidate candidateCost currentCost)

theorem global_rank_optimum {n k w : Nat} (G : Program n k) (candidate : Fin n→Wire n k)
    (candidateCost currentCost : Fin w→Wire n k)
    (W : Var (indexedSystem G candidate candidateCost currentCost)→
      Var (indexedSystem G candidate candidateCost currentCost)→Bool)
    (hW : CoordinatePoint (PaperIVBalanced1078.canonicalRows
      (indexedSystem G candidate candidateCost currentCost)) W)
    (hcomp : ∀ a,costWord G candidateCost a=costWord G currentCost (neighbour G candidate a)) :
    let z:=PaperIVBalanced1078.recoverSource W
    let a : Fin n→Bool := fun j=>z (wireIndex (.inl (input j)))
    unsignedValue (costWord G currentCost a)≤unsignedValue (costWord G currentCost (neighbour G candidate a)) := by
  exact indexed_nonzero_optimum G candidate candidateCost currentCost _ (canonical_recover _ W hW).1 hcomp

theorem global_row_incidence {n k w : Nat} (G : Program n k) (candidate : Fin n→Wire n k)
    (candidateCost currentCost : Fin w→Wire n k) :
    let R:=indexedSystem G candidate candidateCost currentCost
    (∀ v,rowIncidence v (PaperIVBalanced1078.canonicalRows R)≤3) ∧
    ∀ p∈PaperIVBalanced1078.canonicalRows R,p.length≤3 ∧ (rowSupport p).card≤3 := by
  exact (gate_compiler_bounds (indexedRows G candidate candidateCost currentCost)).2.2

end ATG.PaperIVBalanced1079
