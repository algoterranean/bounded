import Std
namespace ATG.Robust3258
def badCount (base : Nat) (rs : List Nat) : Nat :=
  (rs.filter (fun n => decide (base<n))).length

theorem rank_budget (base : Nat) (rs : List Nat)
    (h : ∀ a∈rs, base≤a) :
    base*rs.length+badCount base rs≤rs.sum := by
  induction rs with
  | nil => simp [badCount]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hh : ∀ a∈xs, base≤a := by intro a ha;exact h a (by simp [ha])
    have hi := ih hh
    by_cases hb : base<x
    · have hx1 : base+1≤x := by omega
      simp [badCount,hb,Nat.mul_succ] at hi ⊢
      omega
    · simp [badCount,hb,Nat.mul_succ] at hi ⊢
      omega

theorem robust_extract (M good bad base used cap : Nat)
    (partition : good+bad=M)
    (rankLower : M*base+bad≤used)
    (rankUpper : used≤M*base+cap) :
    bad≤cap ∧ M-cap≤good := by omega

theorem half_good (M good bad base used : Nat)
    (partition : good+bad=M)
    (rankLower : M*base+bad≤used)
    (rankUpper : used≤M*base+M/2) :
    (M+1)/2≤good := by omega

theorem sampled_or_all_bad (M good bad cap q : Nat)
    (_part : good+bad=M) (hb : bad≤cap) (hq : cap<q) (_hp:q≤M) :
    ¬q≤bad := by omega

theorem exact_gap (N K M delta cap : Nat)
    (upper : K≤N+M*delta+cap) (hc : cap≤M) :
    K+(M-cap)≤N+M*(delta+1) := by
  rw [Nat.mul_succ]
  omega

#print axioms rank_budget
#print axioms robust_extract
#print axioms half_good
#print axioms sampled_or_all_bad
#print axioms exact_gap
end ATG.Robust3258
