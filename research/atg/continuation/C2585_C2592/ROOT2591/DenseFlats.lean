import Std
namespace DenseFlats2591
/-- Exact rank drop when restricting a rowspace to a common kernel,
with the finite linear algebra rank identity supplied explicitly. -/
theorem rank_drop (rankOld intersection rankNew k : Nat)
    (h : rankNew+intersection=rankOld) (meet : 0<intersection)
    (cap : rankOld≤k) : rankNew<k := by omega

/-- Equal-size affine cosets partition the density. If their total
success count meets threshold times the number of cosets, one
conditional count meets the threshold. Integer-scaled interface. -/
theorem some_dense_branch (counts : List Nat) (threshold : Nat)
    (nonempty : counts≠[])
    (h : threshold*counts.length ≤ counts.sum) :
    ∃ c∈counts, threshold≤c := by
  induction counts with
  | nil => contradiction
  | cons c cs ih =>
    by_cases hc : threshold≤c
    · exact ⟨c,by simp,hc⟩
    · have hcs : cs≠[] := by
        intro hz; subst cs; simp at h; omega
      have hsum : threshold*cs.length≤cs.sum := by
        simp only [List.length_cons,List.sum_cons,Nat.mul_succ] at h
        omega
      obtain ⟨x,hx,hx'⟩:=ih hcs hsum
      exact ⟨x,by simp [hx],hx'⟩

#print axioms rank_drop
#print axioms some_dense_branch
end DenseFlats2591
