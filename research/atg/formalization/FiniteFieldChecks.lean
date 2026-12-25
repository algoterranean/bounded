import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Exact finite-field linear checks: for any nonzero first coefficient
and arbitrary tail, a uniform linear test has precisely one cancelling
head value per tail. The product of r independent checks has exactly
the corresponding product fiber size. This is the elementary kernel of
the probabilistic wide-OR construction, not yet a circuit lower bound. -/
namespace ATG.FiniteFieldChecks
open BigOperators

variable {F : Type*} [Field F] [Fintype F]
def tailDot {n : Nat} (x a : Fin n → F) : F := ∑ i, x i * a i

def check {n : Nat} (b : F) (x : Fin n → F) (a : F × (Fin n → F)) : F :=
  b*a.1 + tailDot x a.2

def fiberEquiv {n : Nat} (b : F) (hb : b≠0) (x : Fin n → F) (v : F) :
    (Fin n → F) ≃ {a : F × (Fin n → F) // check b x a=v} where
  toFun a := ⟨((v-tailDot x a)/b,a),by simp [check,mul_div_cancel₀,hb]⟩
  invFun a := a.val.2
  left_inv a := rfl
  right_inv a := by
    apply Subtype.ext
    apply Prod.ext
    · change (v-tailDot x a.val.2)/b=a.val.1
      rw [div_eq_iff hb,mul_comm a.val.1 b,sub_eq_iff_eq_add]
      have h := a.property
      unfold check at h
      exact h.symm
    · rfl

noncomputable def repeatedEquiv {n r : Nat} (b : F) (hb : b≠0)
    (x : Fin n → F) (v : Fin r → F) :
    (Fin r → Fin n → F) ≃
      {a : Fin r → F × (Fin n → F) // ∀ i,check b x (a i)=v i} where
  toFun a := ⟨fun i => (fiberEquiv b hb x (v i) (a i)).val,
      fun i => (fiberEquiv b hb x (v i) (a i)).property⟩
  invFun a i := (a.val i).2
  left_inv a := rfl
  right_inv a := by
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val ((fiberEquiv b hb x (v i)).right_inv ⟨a.val i,a.property i⟩)

theorem fiber_card {n : Nat} (b : F) (hb : b≠0) (x : Fin n → F) (v : F)
    [Fintype {a : F × (Fin n → F) // check b x a=v}] :
    Fintype.card {a : F × (Fin n → F) // check b x a=v} = (Fintype.card F)^n := by
  rw [← Fintype.card_congr (fiberEquiv b hb x v)]
  simp

theorem repeated_card {n r : Nat} (b : F) (hb : b≠0) (x : Fin n → F)
    (v : Fin r → F)
    [Fintype {a : Fin r → F × (Fin n → F) // ∀ i,check b x (a i)=v i}] :
    Fintype.card {a : Fin r → F × (Fin n → F) // ∀ i,check b x (a i)=v i} =
      ((Fintype.card F)^n)^r := by
  rw [← Fintype.card_congr (repeatedEquiv b hb x v)]
  simp


section Prime
variable (p : Nat) [Fact p.Prime]

def testOR {r : Nat} (v : Fin r → ZMod p) : ZMod p :=
  1 - ∏ i, (1 - (v i)^(p-1))

theorem indicator_value (x : ZMod p) :
    x^(p-1) = if x=0 then 0 else 1 := by
  classical
  by_cases hx : x=0
  · subst x
    have hp : 0<p-1 := by
      have h := (Fact.out : p.Prime).two_le
      omega
    simp [zero_pow hp.ne']
  · simp [hx,ZMod.pow_card_sub_one_eq_one hx]

theorem testOR_correct {r : Nat} (v : Fin r → ZMod p) :
    testOR p v = if ∀ i,v i=0 then 0 else 1 := by
  classical
  by_cases h : ∀ i,v i=0
  · simp [testOR,indicator_value,h]
  · have hex : ∃ i,v i≠0 := not_forall.mp h
    obtain ⟨i,hi⟩ := hex
    have hz : ∏ j,(1-(v j)^(p-1))=0 := by
      apply Finset.prod_eq_zero (i:=i) (Finset.mem_univ i)
      simp [indicator_value,hi]
    simp [testOR,hz,h]

/-- Failure event for a true nonzero input vector represented by a pivot
b≠0 and tail x. Each check uses genuine independent coefficient tuple.
This is the actual count of failing coefficient arrays. -/
theorem testOR_failure_card {n r : Nat} (b : ZMod p) (hb : b≠0)
    (x : Fin n → ZMod p)
    [Fintype {a : Fin r → ZMod p × (Fin n → ZMod p) //
      testOR p (fun i=>check b x (a i))=0}] :
    Fintype.card {a : Fin r → ZMod p × (Fin n → ZMod p) //
      testOR p (fun i=>check b x (a i))=0} = (p^n)^r := by
  classical
  let e : {a : Fin r → ZMod p × (Fin n → ZMod p) //
      testOR p (fun i=>check b x (a i))=0} ≃
      {a : Fin r → ZMod p × (Fin n → ZMod p) //
        ∀ i,check b x (a i)=(0 : ZMod p)} :=
    Equiv.subtypeEquivRight (fun a=>by
      rw [testOR_correct]
      by_cases h : ∀ i,check b x (a i)=0 <;> simp [h])
  rw [Fintype.card_congr e,repeated_card b hb x (fun _=>0),ZMod.card]

theorem testOR_error_ratio {n r : Nat} (b : ZMod p) (hb : b≠0)
    (x : Fin n → ZMod p)
    [Fintype {a : Fin r → ZMod p × (Fin n → ZMod p) //
      testOR p (fun i=>check b x (a i))=0}] :
    Fintype.card {a : Fin r → ZMod p × (Fin n → ZMod p) //
      testOR p (fun i=>check b x (a i))=0} * p^r =
    Fintype.card (Fin r → ZMod p × (Fin n → ZMod p)) := by
  rw [testOR_failure_card p b hb x]
  simp [Fintype.card_prod,ZMod.card,←mul_pow,mul_comm]


open MvPolynomial in
noncomputable def linearPoly {n : Nat} (a : ZMod p × (Fin n → ZMod p)) :
    MvPolynomial (Option (Fin n)) (ZMod p) :=
  C a.1 * X none + ∑ i, C (a.2 i) * X (some i)

theorem linear_degree {n : Nat} (a : ZMod p × (Fin n → ZMod p)) :
    (linearPoly p a).totalDegree≤1 := by
  unfold linearPoly
  apply le_trans (MvPolynomial.totalDegree_add _ _)
  apply max_le
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

def pivotInput {n : Nat} (b : ZMod p) (x : Fin n → ZMod p) :
    Option (Fin n) → ZMod p
  | none => b
  | some i => x i

theorem linear_eval {n : Nat} (a : ZMod p × (Fin n → ZMod p))
    (b : ZMod p) (x : Fin n → ZMod p) :
    MvPolynomial.eval (pivotInput p b x) (linearPoly p a) = check b x a := by
  simp [linearPoly,pivotInput,check,tailDot,mul_comm]

noncomputable def orPoly {n r : Nat} (A : Fin r → ZMod p × (Fin n → ZMod p)) :
    MvPolynomial (Option (Fin n)) (ZMod p) :=
  1 - ∏ i, (1 - (linearPoly p (A i))^(p-1))

theorem orPoly_eval {n r : Nat} (A : Fin r → ZMod p × (Fin n → ZMod p))
    (b : ZMod p) (x : Fin n → ZMod p) :
    MvPolynomial.eval (pivotInput p b x) (orPoly p A) =
      testOR p (fun i=>check b x (A i)) := by
  simp [orPoly,testOR,linear_eval]

theorem orPoly_degree {n r : Nat} (A : Fin r → ZMod p × (Fin n → ZMod p)) :
    (orPoly p A).totalDegree ≤ r*(p-1) := by
  have subDeg (f : MvPolynomial (Option (Fin n)) (ZMod p)) :
      (1-f).totalDegree≤f.totalDegree := by
    rw [sub_eq_add_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
  apply le_trans (subDeg _)
  apply le_trans (MvPolynomial.totalDegree_finset_prod _ _)
  calc
    (∑ i : Fin r, (1 - (linearPoly p (A i))^(p-1)).totalDegree) ≤
      ∑ _i : Fin r, (p-1) := by
        apply Finset.sum_le_sum
        intro i _
        exact (subDeg _).trans ((MvPolynomial.totalDegree_pow _ _).trans
          (by simpa using Nat.mul_le_mul_left (p-1) (linear_degree p (A i))))
    _ = r*(p-1) := by simp
end Prime

#print axioms fiberEquiv
#print axioms repeatedEquiv
#print axioms fiber_card
#print axioms repeated_card
#print axioms indicator_value
#print axioms testOR_correct
#print axioms testOR_failure_card
#print axioms testOR_error_ratio
#print axioms linear_degree
#print axioms linear_eval
#print axioms orPoly_eval
#print axioms orPoly_degree
end ATG.FiniteFieldChecks
