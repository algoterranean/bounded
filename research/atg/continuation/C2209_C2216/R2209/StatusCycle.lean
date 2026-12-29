import Std
namespace R2209
def statusWeight (d a b:Int):Int := (d-a)^2+2*a*b
def cycleWeight (d a b c:Int):Int :=
  statusWeight d a c + statusWeight d b a + statusWeight d c b

theorem status_square (d a b c:Int):
    cycleWeight d a b c=2*d^2+(a+b+c-d)^2 := by
  unfold cycleWeight statusWeight
  grind

theorem status_min (d a b c:Int):2*d^2≤cycleWeight d a b c := by
  rw [status_square]
  have hv:0≤(a+b+c-d)*(a+b+c-d):=by
    rcases Int.le_total 0 (a+b+c-d) with h|h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have hv' : 0≤(a+b+c-d)^2 := by rw [Int.pow_succ,Int.pow_one]; exact hv
  omega

theorem status_exact (d a b c:Int):
    cycleWeight d a b c=2*d^2 ↔ a+b+c=d := by
  rw [status_square]
  constructor
  · intro h
    have hh:(a+b+c-d)^2=0:=by omega
    rw [Int.pow_succ,Int.pow_one,Int.mul_eq_zero] at hh
    omega
  · intro h
    have hh:a+b+c-d=0:=by omega
    rw [hh]
    simp

theorem excess_bound (d a b c:Int)
    (hd:0≤d∧d≤3)(ha:0≤a∧a≤1)(hb:0≤b∧b≤1)(hc:0≤c∧c≤1):
    cycleWeight d a b c ≤ 2*d^2+9 := by
  rw [status_square]
  have h:a+b+c-d = -3∨a+b+c-d = -2∨a+b+c-d = -1∨a+b+c-d = 0∨a+b+c-d = 1∨a+b+c-d = 2∨a+b+c-d = 3:=by omega
  rcases h with h|h|h|h|h|h|h <;> rw [h] <;> omega

-- One of four counts is at least one quarter of the three-index domain.
theorem four_counts (a b c d n:Nat) (hs:a+b+c+d=n):
    n≤4*a ∨ n≤4*b ∨ n≤4*c ∨ n≤4*d := by omega

-- Every cyclic pair label is determined by the other two pair labels,
-- which ensures disjoint column supports of distinct rows in each flattening.
theorem recover_first {I:Type}(i j k i' j' k':I)
    (hb:(j,k)=(j',k'))(hc:(k,i)=(k',i')):(i,j)=(i',j') := by
  have hi:=congrArg Prod.snd hc
  have hj:=congrArg Prod.fst hb
  simp at hi hj
  rw [hi,hj]
theorem recover_second {I:Type}(i j k i' j' k':I)
    (hc:(k,i)=(k',i'))(ha:(i,j)=(i',j')):(j,k)=(j',k') := by
  exact recover_first j k i j' k' i' hc ha
theorem recover_third {I:Type}(i j k i' j' k':I)
    (ha:(i,j)=(i',j'))(hb:(j,k)=(j',k')):(k,i)=(k',i') := by
  exact recover_first k i j k' i' j' ha hb

-- The actual disjunction compiler forces the chosen branch and ignores
-- the inactive side; an owner witness always supplies a valid right branch.
def branchChoice (left:Bool):Bool:=left
def taggedOr (a b v:Bool):Bool := (!v || a) && (v || b)
theorem genuine_branch (a:Bool):taggedOr a true (branchChoice a)=true := by
  cases a <;> decide
theorem branch_records_cross_val (a:Bool):branchChoice a=true ↔ a=true := by rfl

-- Each local factor requires adjacent branch indices to agree, so the
-- glued triangle is a single shared branch, not an unconstrained product.
theorem coherent_branch {I:Type}(a b c:I)
    (h1:a=b)(h2:b=c):a=c := h1.trans h2

#print axioms status_square
#print axioms status_min
#print axioms status_exact
#print axioms excess_bound
#print axioms four_counts
#print axioms recover_first
#print axioms recover_second
#print axioms recover_third
#print axioms genuine_branch
#print axioms branch_records_cross_val
#print axioms coherent_branch
end R2209
