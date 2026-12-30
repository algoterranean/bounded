import Std
namespace ATG.Pencil3194

-- Exact modified source counts (P positives, L literal occurrences,
-- C clauses, v repeated occurring input variables).
def E (P L C : Nat) := 5+P+L+3*C
def A (P L C : Nat) := 11+3*P+3*L+7*C
def B (P L C v : Nat) := 4+(if C>0 then 1 else 0)+P+L+2*C+v
def M (P L C : Nat) := E P L C + A P L C
def D (P L C v : Nat) := 4*A P L C + B P L C v

theorem derivative_gap (P L C v : Nat) :
    D P L C v - 3*M P L C =
      P+L+v+(if C>0 then 1 else 0) := by
  unfold D M E A B
  split <;> omega

theorem mode_order (P L C v : Nat) :
    3*M P L C < D P L C v+1 := by
  unfold D M E A B
  split <;> omega

theorem defect_lower (P L C v : Nat) :
    2*M P L C≤D P L C v-M P L C := by
  unfold D M E A B
  split <;> omega

-- In the corner support, all entries partition into last-column lane
-- and first-column last-row lane. Over characteristic two their
-- disjoint sum is the original zero-upper-left matrix.
theorem border_partition (z : Bool)(rowTail colTail : Bool)
    (h : rowTail=false→colTail=false→z=false) :
    Bool.xor (z && colTail) (z && rowTail && !colTail)=z := by
  cases rowTail <;> cases colTail <;> cases z <;> simp_all

-- Original constant binary coefficients cancel from E=B+β A
-- when A upper-left identity. This is the scalar corner calculation.
theorem corner_cancel (β diag : Bool) :
    Bool.xor (β && diag) (β && diag)=false := by
  cases β <;> cases diag <;> decide

-- Every detector on scalar padded block is zero in F2 (A must be 1).
theorem scalar_detector (x : Bool) : Bool.xor (x&&x) x=false := by
  cases x <;> decide

-- Exact defect invariance of diagonal addition.
theorem padded_defect (k n p : Nat) : (k+p)-(n+p)=k-n := by omega

#print axioms derivative_gap
#print axioms mode_order
#print axioms defect_lower
#print axioms border_partition
#print axioms corner_cancel
#print axioms scalar_detector
#print axioms padded_defect
end ATG.Pencil3194
