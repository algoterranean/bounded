import BooleanTensorBasis
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FieldSimp

/-! Exact low-degree Boolean polynomial functions lie in the low-cardinality
span of the affine character tensor basis; character products have actual
low-degree polynomial representatives. -/
namespace ATG.BooleanTensorLower
open scoped BigOperators
open MvPolynomial
noncomputable section
variable {K I : Type*} [Field K] [DecidableEq I]

def bitVec (x : I→Bool) (i : I) : K := if x i then 1 else 0
def monoFun (S : Finset I) (x : I→Bool) : K := ∏ i∈S, bitVec x i
def charSpace (w : K) (T : Set (Finset I)) : Submodule K ((I→Bool)→K) :=
  Submodule.span K (charProduct w '' T)
def lowSpace (w : K) (d : Nat) : Submodule K ((I→Bool)→K) :=
  charSpace w {S | S.card≤d}
def highSpace (w : K) (d : Nat) : Submodule K ((I→Bool)→K) :=
  charSpace w {S | d≤S.card}

theorem char_mem (w : K) (T : Set (Finset I)) {S : Finset I} (h : S∈T) :
    charProduct w S ∈ charSpace w T :=
  Submodule.subset_span ⟨S,h,rfl⟩

theorem charSpace_mono (w : K) {T U : Set (Finset I)} (h : T⊆U) :
    charSpace w T≤charSpace w U :=
  Submodule.span_mono (Set.image_mono h)

theorem bit_mul_char (w : K) (hw : w≠1) (a : I) (S : Finset I) (ha : a∉S) :
    (fun x=>bitVec x a) * charProduct w S =
      (w-1)⁻¹ • (charProduct w (insert a S) - charProduct w S) := by
  funext x
  simp only [Pi.mul_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,bitVec]
  unfold charProduct
  rw [Finset.prod_insert ha]
  cases h : x a
  · simp [h]
  · simp only [h,if_true,one_mul]
    have hn : w-1≠0 := sub_ne_zero.mpr hw
    field_simp

theorem bit_mul_space (w : K) (hw : w≠1) (a : I) (T : Finset I) (ha : a∉T)
    {f : (I→Bool)→K} (hf : f∈charSpace w {S | S⊆T}) :
    (fun x=>bitVec x a)*f∈charSpace w {S | S⊆insert a T} := by
  let M := charSpace w {S | S⊆insert a T}
  change (fun x=>bitVec x a)*f ∈ M
  unfold charSpace at hf
  refine Submodule.span_induction (p:=fun f _ => (fun x=>bitVec x a)*f∈M) ?_ ?_ ?_ ?_ hf
  · intro f hf
    obtain ⟨S,hS,rfl⟩ := hf
    change S⊆T at hS
    have ha' : a∉S := fun h=>ha (hS h)
    rw [bit_mul_char w hw a S ha']
    apply M.smul_mem
    apply M.sub_mem
    · apply char_mem
      exact Finset.insert_subset_insert a hS
    · apply char_mem
      exact hS.trans (Finset.subset_insert a T)
  · simp
  · intro f g hf hg ihf ihg
    rw [mul_add]
    exact M.add_mem ihf ihg
  · intro c f hf ih
    rw [mul_smul_comm]
    exact M.smul_mem c ih

theorem mono_mem_charSpace (w : K) (hw : w≠1) (T : Finset I) :
    monoFun (K:=K) T ∈ charSpace w {S | S⊆T} := by
  induction T using Finset.induction_on with
  | empty =>
    have he : monoFun (K:=K) (∅:Finset I)=charProduct w ∅ := by
      funext x
      simp [monoFun,charProduct]
    rw [he]
    apply char_mem
    exact Finset.Subset.refl _
  | insert a T ha ih =>
    have he : monoFun (K:=K) (insert a T)=(fun x=>bitVec x a)*monoFun T := by
      funext x
      simp [monoFun,Finset.prod_insert ha]
    rw [he]
    exact bit_mul_space w hw a T ha ih

theorem mono_mem_low (w : K) (hw : w≠1) (T : Finset I) (d : Nat) (h : T.card≤d) :
    monoFun (K:=K) T∈lowSpace w d := by
  apply charSpace_mono w (T:={S|S⊆T}) (U:={S|S.card≤d}) _ (mono_mem_charSpace w hw T)
  intro S hs
  exact (Finset.card_le_card hs).trans h

def evalBool (P : MvPolynomial I K) (x : I→Bool) : K := eval (bitVec x) P

theorem evalBool_monomial (a : I→₀ Nat) (c : K) :
    evalBool (monomial a c) = c • monoFun (K:=K) a.support := by
  funext x
  rw [evalBool,eval_monomial]
  simp only [Pi.smul_apply,smul_eq_mul,monoFun,Finsupp.prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have h : a i≠0 := Finsupp.mem_support_iff.mp hi
  unfold bitVec
  cases hx : x i <;> simp [hx,h]

theorem support_card_le (a : I→₀ Nat) : a.support.card≤a.sum (fun _ e=>e) := by
  unfold Finsupp.sum
  simpa using (Finset.sum_le_sum (s:=a.support) (f:=fun _=>1) (g:=fun i=>a i)
    fun i hi=>Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))

theorem evalBool_mem_low (w : K) (hw : w≠1) (P : MvPolynomial I K)
    (d : Nat) (hd : P.totalDegree≤d) :
    evalBool P∈lowSpace w d := by
  classical
  have he : evalBool P = ∑ a∈P.support, evalBool (monomial a (P.coeff a)) := by
    funext x
    unfold evalBool
    simp only [Finset.sum_apply]
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [he]
  apply Submodule.sum_mem
  intro a ha
  rw [evalBool_monomial]
  apply Submodule.smul_mem
  exact mono_mem_low w hw a.support d
    ((support_card_le a).trans ((le_totalDegree ha).trans hd))

def charPoly (w : K) (T : Finset I) : MvPolynomial I K :=
  ∏ i∈T, (C 1 + C (w-1)*X i)

theorem charPoly_eval (w : K) (T : Finset I) :
    evalBool (charPoly w T)=charProduct w T := by
  funext x
  unfold evalBool charPoly charProduct
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [map_add,map_mul,eval_C,eval_C,eval_X]
  unfold bitVec
  cases hx : x i <;> simp [hx]

theorem factor_degree (w : K) (i : I) :
    (C 1 + C (w-1)*X i : MvPolynomial I K).totalDegree≤1 := by
  apply (totalDegree_add _ _).trans
  rw [totalDegree_C]
  apply max_le (by omega)
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X])

theorem charPoly_degree (w : K) (T : Finset I) : (charPoly w T).totalDegree≤T.card := by
  induction T using Finset.induction_on with
  | empty => simp [charPoly]
  | insert a T ha ih =>
    unfold charPoly at *
    rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha]
    exact (totalDegree_mul _ _).trans (by have h := factor_degree w a; omega)

theorem evalBool_mul (P Q : MvPolynomial I K) :
    evalBool (P*Q)=evalBool P*evalBool Q := by
  funext x
  simp [evalBool]

/-- In the genuine independent tensor family, low and high spans with
disjoint cardinality ranges have zero intersection. -/
theorem low_high_disjoint [Fintype I] (w : K) (hw : w≠1) {a b : Nat} (h : a<b) :
    Disjoint (lowSpace (I:=I) w a) (highSpace (I:=I) w b) := by
  unfold lowSpace highSpace charSpace
  apply (tensor_linearIndependent (I:=I) w hw).disjoint_span_image
  rw [Set.disjoint_left]
  intro S hs ht
  change S.card≤a at hs
  change b≤S.card at ht
  omega

#print axioms char_mem
#print axioms charSpace_mono
#print axioms bit_mul_char
#print axioms bit_mul_space
#print axioms mono_mem_charSpace
#print axioms mono_mem_low
#print axioms evalBool_monomial
#print axioms support_card_le
#print axioms evalBool_mem_low
#print axioms charPoly_eval
#print axioms factor_degree
#print axioms charPoly_degree
#print axioms evalBool_mul
#print axioms low_high_disjoint
end
end ATG.BooleanTensorLower
