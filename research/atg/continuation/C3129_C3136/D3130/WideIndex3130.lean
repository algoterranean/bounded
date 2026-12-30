import Std
namespace ATG.WideIndex3130

def declLen (m : Nat) := 6*m+18
def declT (m : Nat) := 8*m+25
def litLen (name : Nat) := 3*(name+3)
def litT (name : Nat) := 4*(name+1)+7
def clauseT (ls : List Nat) := 7+(ls.map litT).sum
def clauseLen (ls : List Nat) := 6+(ls.map litLen).sum

theorem literal_run_count (name : Nat) :
    litLen name = 3+3*(name+1)+3 ∧
    litT name = 3+3*(name+1)+3+(name+1)+1 := by
  unfold litLen litT
  omega

theorem declaration_counts (m : Nat) :
    declLen m=3*(2*m+6) ∧ declT m=8*m+25 := by
  unfold declLen declT
  omega

theorem clause_cons_counts (name : Nat)(ls : List Nat) :
    clauseT (name::ls)=clauseT ls+litT name ∧
    clauseLen (name::ls)=clauseLen ls+litLen name := by
  simp [clauseT,clauseLen]
  omega

def suffixLen (m k C V : Nat) :=
   24*m*k+12*k*(k-1)+153*k+3*V+6*C

def suffixTime (m k C V : Nat) :=
   34*m*k+17*k*(k-1)+182*k+4*V+8*C

theorem suffix_none_step (m k C V : Nat) :
   suffixLen m (k+1) C V=suffixLen m k C V+24*(m+k)+153 := by
  unfold suffixLen
  cases k with
  | zero => simp; omega
  | succ k =>
    simp only [Nat.add_sub_cancel,Nat.mul_add,Nat.add_mul]
    omega

theorem suffix_time_step (m k C V : Nat) :
   suffixTime m (k+1) (C+1) (V+(m+k)) =
     suffixTime m k C V+34*(m+k)+149+24+4*(m+k)+17 := by
  unfold suffixTime
  cases k with
  | zero => simp; omega
  | succ k =>
    simp only [Nat.add_sub_cancel,Nat.mul_add,Nat.add_mul]
    omega

-- Full source register of indexed distinguishing bits must be injective.
theorem indexed_summary_injective {S X : Type}
    (f : S→X) (read : X→Nat→Bool) (raw : S→Nat→Bool)
    (exact : ∀ s i,read (f s) i=raw s i)
    (distinguish : ∀ s t,(∀ i,raw s i=raw t i)→s=t)
    (s t : S) (h : f s=f t) : s=t := by
  apply distinguish
  intro i
  rw [← exact s i,← exact t i,h]

#print axioms literal_run_count
#print axioms declaration_counts
#print axioms clause_cons_counts
#print axioms suffix_none_step
#print axioms suffix_time_step
#print axioms indexed_summary_injective
end ATG.WideIndex3130
