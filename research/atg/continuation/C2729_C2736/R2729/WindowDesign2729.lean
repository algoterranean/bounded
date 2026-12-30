import WindowLabel2729
import FieldDesign2729
namespace R2729
open Polynomial
open ATG.PaperII
variable (F:Type) [Field F]

/-- One bit per polynomial coefficient is sufficient: c is chosen larger
than the entire window-label exponent, so no bit-packing overhead is needed. -/
noncomputable def bitPoly : List Bool → F[X]
  | [] => 0
  | b::bs => C (if b then 1 else 0) + X*bitPoly bs

theorem bitPoly_zero (b:Bool) (bs:List Bool) :
    (bitPoly F (b::bs)).coeff 0=(if b then 1 else 0) := by
  cases b <;> simp [bitPoly,coeff_add,coeff_X_mul_zero]
theorem bitPoly_succ (b:Bool) (bs:List Bool) (j:Nat) :
    (bitPoly F (b::bs)).coeff (j+1)=(bitPoly F bs).coeff j := by
  cases b <;> simp [bitPoly,coeff_add,coeff_X_mul,coeff_one]

theorem bitPoly_degree (bs:List Bool) :
    (bitPoly F bs).natDegree≤bs.length := by
  induction bs with
  | nil => simp [bitPoly]
  | cons b bs ih =>
    simp only [bitPoly,List.length_cons]
    apply le_trans (Polynomial.natDegree_add_le _ _)
    apply max_le
    · cases b <;> simp
    · apply le_trans Polynomial.natDegree_mul_le
      rw [Polynomial.natDegree_X]
      omega

theorem bitPoly_inj_len {u v:List Bool} (hlen:u.length=v.length)
    (h:bitPoly F u=bitPoly F v) : u=v := by
  induction u generalizing v with
  | nil => simpa using hlen.symm
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have hzero:=congrArg (fun P:F[X]=>P.coeff 0) h
      change (bitPoly F (a::u)).coeff 0=(bitPoly F (b::v)).coeff 0 at hzero
      rw [bitPoly_zero,bitPoly_zero] at hzero
      have hab:a=b := by cases a <;> cases b <;> simp_all
      have htail : bitPoly F u=bitPoly F v := by
        apply Polynomial.ext
        intro j
        have he:=congrArg (fun P:F[X]=>P.coeff (j+1)) h
        change (bitPoly F (a::u)).coeff (j+1)=(bitPoly F (b::v)).coeff (j+1) at he
        rw [bitPoly_succ,bitPoly_succ] at he
        exact he
      subst b
      have hv:=ih (by simpa using hlen) htail
      rw [hv]

variable [Fintype F] [DecidableEq F]
noncomputable def windowPoly (N A B n:Nat) (c x:Word) : F[X] :=
  bitPoly F (windowLabel N A B n c x)

theorem windowPoly_degree (N A B n:Nat) (c x:Word)
    (hn:n≤N^A) (hc:c.length≤B) (hx:x.length=n) :
    (windowPoly F N A B n c x).natDegree≤2*capacity N A B := by
  unfold windowPoly
  exact le_trans (bitPoly_degree F _) (le_of_eq (windowLabel_length N A B n c x hn hc hx))

theorem windowPoly_injective (N A B:Nat) {n m:Nat} {c d x y:Word}
    (hn:n≤N^A) (hm:m≤N^A) (hc:c.length≤B) (hd:d.length≤B)
    (hx:x.length=n) (hy:y.length=m)
    (h:windowPoly F N A B n c x=windowPoly F N A B m d y) :
    n=m ∧ c=d ∧ x=y := by
  apply windowLabel_inj N A B hn hm hc hd hx hy
  apply bitPoly_inj_len F
  · rw [windowLabel_length N A B n c x hn hc hx,windowLabel_length N A B m d y hm hd hy]
  · exact h

/-- Actual fixed-width historical labels of different public lengths and
different circuit/point bytes induce distinct blocks with paid overlap. -/
theorem window_overlap (N A B:Nat) {n m:Nat} {c d x y:Word}
    (hn:n≤N^A) (hm:m≤N^A) (hc:c.length≤B) (hd:d.length≤B)
    (hx:x.length=n) (hy:y.length=m)
    (hne:¬(n=m ∧ c=d ∧ x=y)) :
    (graphBlock (windowPoly F N A B n c x) ∩ graphBlock (windowPoly F N A B m d y)).card≤2*capacity N A B := by
  apply overlap_degree
  · intro he
    exact hne (windowPoly_injective F N A B hn hm hc hd hx hy he)
  · exact windowPoly_degree F N A B n c x hn hc hx
  · exact windowPoly_degree F N A B m d y hm hd hy

#print axioms bitPoly_zero
#print axioms bitPoly_succ
#print axioms bitPoly_degree
#print axioms bitPoly_inj_len
#print axioms windowPoly_degree
#print axioms windowPoly_injective
#print axioms window_overlap
end R2729
