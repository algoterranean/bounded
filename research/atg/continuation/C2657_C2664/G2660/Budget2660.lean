import Leaves2660
namespace ATG.G2660
inductive BudgetTree where
  | reject
  | leaf (l : Leaf)
  | fork (no yes : BudgetTree)

def BudgetTree.enumerate : BudgetTree→Nat→List (List Bool)
  | .reject,_ => []
  | .leaf l,k => if (support l.fixed l.output).length≤k then outputs l.fixed l.output else []
  | .fork _ _,0 => []
  | .fork l r,k+1 => l.enumerate k ++ r.enumerate k

theorem BudgetTree.bound (t : BudgetTree) (k : Nat) :
    (t.enumerate k).length≤2^k := by
  induction t generalizing k with
  | reject => simp [BudgetTree.enumerate]
  | leaf l =>
    simp only [BudgetTree.enumerate]
    split
    · rename_i h; rw [outputs_size]
      exact Nat.pow_le_pow_right (by decide) h
    · simp
  | fork l r ihl ihr =>
    cases k with
    | zero => simp [BudgetTree.enumerate]
    | succ k =>
      simp only [BudgetTree.enumerate,List.length_append,Nat.pow_succ]
      have hl:=ihl k
      have hr:=ihr k
      omega

def BudgetTree.follow : BudgetTree→List Bool→Option Leaf
  | .leaf l,[] => some l
  | .fork l r,b::bs => if b then r.follow bs else l.follow bs
  | _,_ => none

/-- An individual path may be cheap even when other paths would require
arbitrarily many category labels or free output coordinates. -/
theorem BudgetTree.true_path (t : BudgetTree) (path : List Bool) (k : Nat)
    (l : Leaf) (z : Nat→Bool)
    (hf:t.follow path=some l) (hc:compatible l.fixed z)
    (paid:path.length+(support l.fixed l.output).length≤k):
    l.output.map (Lit.val z)∈t.enumerate k := by
  induction t generalizing path k with
  | reject => cases path <;> simp [BudgetTree.follow] at hf
  | leaf a =>
    cases path with
    | nil =>
      simp [BudgetTree.follow] at hf
      subst a
      have hbudget:(support l.fixed l.output).length≤k:=by simpa using paid
      simp only [BudgetTree.enumerate,if_pos hbudget]
      exact outputs_contains l.fixed l.output z hc
    | cons b bs => simp [BudgetTree.follow] at hf
  | fork a b iha ihb =>
    cases path with
    | nil => simp [BudgetTree.follow] at hf
    | cons c cs =>
      cases k with
      | zero => simp at paid
      | succ k =>
        have hp:cs.length+(support l.fixed l.output).length≤k:=by simp at paid;omega
        cases c
        · exact List.mem_append_left _ (iha cs k (by simpa [BudgetTree.follow] using hf) hp)
        · exact List.mem_append_right _ (ihb cs k (by simpa [BudgetTree.follow] using hf) hp)

#print axioms BudgetTree.bound
#print axioms BudgetTree.true_path
end ATG.G2660
