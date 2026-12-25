import FiniteFieldChecks
import PolynomialApproxComposition

/-! Uniform arbitrary finite-arity wide-OR polynomials over prime fields.
The coefficient sample space does not depend on the input's nonzero
pivot; a pivot is chosen only in the counting proof. -/
namespace ATG.ArbitraryFieldChecks
open MvPolynomial BigOperators ATG.PolynomialApproxComposition
noncomputable section

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι]

def dot (x a : ι→F) : F := ∑ i,x i*a i

/-- Move the dot product by c via a single nonzero coordinate j. -/
def shift (x : ι→F) (j : ι) (c : F) (a : ι→F) : ι→F := by
  classical
  exact fun i=>a i + if i=j then c/x j else 0

theorem shift_dot (x : ι→F) (j : ι) (hj : x j≠0) (c : F) (a : ι→F) :
    dot x (shift x j c a)=dot x a+c := by
  classical
  simp only [dot,shift,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [mul_div_cancel₀ _ hj]

omit [Fintype ι] in
theorem shift_add (x : ι→F) (j : ι) (c d : F) (a : ι→F) :
    shift x j c (shift x j d a) = shift x j (d+c) a := by
  classical
  funext i
  simp only [shift]
  by_cases hi : i=j
  · simp [hi,add_div,add_assoc]
  · simp [hi]

omit [Fintype ι] in
theorem shift_zero (x : ι→F) (j : ι) (a : ι→F) :
    shift x j 0 a=a := by
  classical
  funext i
  simp [shift]

def ZeroFiber (x : ι→F) := {a : ι→F // dot x a=0}

def uniformDotEquiv (x : ι→F) (j : ι) (hj : x j≠0) :
    (ι→F) ≃ F × ZeroFiber x where
  toFun a := ⟨dot x a,⟨shift x j (-dot x a) a,by rw [shift_dot x j hj,add_neg_cancel]⟩⟩
  invFun a := shift x j a.1 a.2.val
  left_inv a := by
    simp [shift_add,shift_zero]
  right_inv a := by
    rcases a with ⟨v,a⟩
    have hv : dot x (shift x j v a.val)=v := by rw [shift_dot x j hj,a.property,zero_add]
    apply Prod.ext
    · exact hv
    · apply Subtype.ext
      change shift x j (-dot x (shift x j v a.val)) (shift x j v a.val)=a.val
      rw [hv,shift_add,add_neg_cancel,shift_zero]

section Prime
variable (p : Nat) [Fact p.Prime]
variable [DecidableEq ι]

/-- Finite coefficient arrays always sampled from the same space. -/
abbrev Probe (r : Nat) (ι : Type*) := Fin r → ι → ZMod p

def Failure {r : Nat} (x : ι→ZMod p) (A : Probe p r ι) : Prop :=
  ∀ i,dot x (A i)=0

def uniformRepeatedEquiv {r : Nat} (x : ι→ZMod p) (j : ι) (hj : x j≠0) :
    Probe p r ι ≃ (Fin r→ZMod p) × {A : Probe p r ι // Failure p x A} where
  toFun A := ⟨fun i=>dot x (A i),⟨fun i=>shift x j (-dot x (A i)) (A i),
    fun i=>by rw [shift_dot x j hj,add_neg_cancel]⟩⟩
  invFun A i := shift x j (A.1 i) (A.2.val i)
  left_inv A := by
    funext i
    simp [shift_add,shift_zero]
  right_inv A := by
    rcases A with ⟨v,A⟩
    have hv : ∀ i,dot x (shift x j (v i) (A.val i))=v i := by
      intro i
      rw [shift_dot x j hj,A.property i,zero_add]
    apply Prod.ext
    · exact funext hv
    · apply Subtype.ext
      funext i
      change shift x j (-dot x (shift x j (v i) (A.val i))) (shift x j (v i) (A.val i))=A.val i
      rw [hv,shift_add,add_neg_cancel,shift_zero]

theorem failure_ratio {r : Nat} (x : ι→ZMod p) (hx : ∃ j,x j≠0)
    [Fintype {A : Probe p r ι // Failure p x A}] :
    Fintype.card {A : Probe p r ι // Failure p x A} * p^r =
      Fintype.card (Probe p r ι) := by
  classical
  obtain ⟨j,hj⟩ := hx
  have h := Fintype.card_congr (uniformRepeatedEquiv p x j hj (r:=r))
  rw [Fintype.card_prod] at h
  simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin] at h ⊢
  rw [mul_comm]
  exact h.symm

def wideOr {r : Nat} (A : Probe p r ι) : MvPolynomial ι (ZMod p) :=
  1-∏ i, (1-(∑ j,C (A i j)*X j)^(p-1))

def trueOr (x : ι→ZMod p) : ZMod p := if ∀ i,x i=0 then 0 else 1

omit [DecidableEq ι] in
theorem wideOr_eval {r : Nat} (A : Probe p r ι) (x : ι→ZMod p) :
    eval x (wideOr p A) = ATG.FiniteFieldChecks.testOR p (fun i=>dot x (A i)) := by
  simp [wideOr,ATG.FiniteFieldChecks.testOR,dot,mul_comm]

omit [DecidableEq ι] in
theorem wideOr_degree {r : Nat} (A : Probe p r ι) :
    (wideOr p A).totalDegree≤r*(p-1) := by
  have subDeg (f : MvPolynomial ι (ZMod p)) : (1-f).totalDegree≤f.totalDegree := by
    rw [sub_eq_add_neg]
    exact (totalDegree_add _ _).trans (by simp)
  unfold wideOr
  apply (subDeg _).trans
  apply (totalDegree_finset_prod _ _).trans
  calc
    (∑ i : Fin r, (1-(∑ j,C (A i j)*X j)^(p-1)).totalDegree) ≤
        ∑ _i : Fin r, (p-1) := by
      apply Finset.sum_le_sum
      intro i _
      have h : (∑ j,C (A i j)*X j : MvPolynomial ι (ZMod p)).totalDegree≤1 := by
        apply totalDegree_finsetSum_le
        intro j _
        exact (totalDegree_mul _ _).trans (by simp)
      exact (subDeg _).trans ((totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (p-1) h))
    _ = r*(p-1) := by simp

omit [DecidableEq ι] in
theorem wideOr_zero {r : Nat} (A : Probe p r ι) (x : ι→ZMod p)
    (h : ∀ i,x i=0) : eval x (wideOr p A)=trueOr p x := by
  rw [wideOr_eval,ATG.FiniteFieldChecks.testOR_correct]
  simp [dot,h,trueOr]

omit [DecidableEq ι] in
theorem wideOr_nonzero_error {r : Nat} (A : Probe p r ι) (x : ι→ZMod p)
    (h : ∃ i,x i≠0) :
    eval x (wideOr p A)≠trueOr p x ↔ Failure p x A := by
  have hn : ¬∀ i,x i=0 := by rintro h'; obtain ⟨j,hj⟩:=h; exact hj (h' j)
  simp only [wideOr_eval,ATG.FiniteFieldChecks.testOR_correct,trueOr,hn,if_false,Failure]
  by_cases h' : ∀ i,dot x (A i)=0 <;> simp [h']

theorem wideOr_error_count {r : Nat} (x : ι→ZMod p) (hx : ∃ j,x j≠0) :
    (by classical exact
      (Finset.univ.filter (fun A : Probe p r ι=> eval x (wideOr p A)≠trueOr p x)).card) * p^r =
      Fintype.card (Probe p r ι) := by
  classical
  have h : (Finset.univ.filter (fun A : Probe p r ι=>eval x (wideOr p A)≠trueOr p x)) =
      Finset.univ.filter (fun A=>Failure p x A) := by
    ext A; simp [wideOr_nonzero_error p A x hx]
  rw [h,← Fintype.card_ofFinset]
  exact failure_ratio p x hx

end Prime

#print axioms shift_dot
#print axioms shift_add
#print axioms shift_zero
#print axioms uniformDotEquiv
#print axioms uniformRepeatedEquiv
#print axioms failure_ratio
#print axioms wideOr_eval
#print axioms wideOr_degree
#print axioms wideOr_zero
#print axioms wideOr_nonzero_error
#print axioms wideOr_error_count
end
end ATG.ArbitraryFieldChecks
