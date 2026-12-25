import PaperIVSeries1083GateDiv
namespace ATG.PaperIVSeries1083.Gate
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATG.PaperIVSeries1082.Word
set_option linter.unusedSimpArgs false
theorem eval_opHalf (n : NEnv listModel) (S : SEnv listModel) (k x z : E) (d : Nat) :
    Eval listModel n S (opHalf k x z d) ↔
       val (ev n S k d) (S 0) (ev n S z d)=val (ev n S k d) (S 0) (ev n S x d)/2 := by
  rw [opHalf,sub3,eval_subBound]
  let K:=ev n S k d
  let X:=ev n S x d
  let Z:=ev n S z d
  simp [halfBase,bitF,iff,imp,PaperI.NativeFormula.and,bit,lt,le,eq,free,succ,one,mul,add,all,
    Eval,evalTerm,subNEnv,subSEnv,listModel,push,twice,readRow,K,X,Z,ev,← iff_iff_implies_and_implies]
  change (∀ j≤K+K,j≠K+K →((readRow (K+K) Z (S 0) j=true →
     (j+1≤K+K ∧ j+1≠K+K) ∧ readRow (K+K) X (S 0) (j+1)=true) ∧
     (j+1≤K+K → j+1≠K+K → readRow (K+K) X (S 0) (j+1)=true → readRow (K+K) Z (S 0) j=true))) ↔ val K (S 0) Z=val K (S 0) X/2
  rw [show K+K=2*K by omega]
  have hbound : val K (S 0) X/2 < 2^(2*K) := (Nat.div_le_self _ _).trans_lt (val_bound _ _ _)
  rw [←value_word (2*K) _ hbound]
  change _ ↔ value (2*K) (readRow (2*K) Z (S 0))=value (2*K) (fun j=>(val K (S 0) X/2).testBit j)
  rw [value_bits_injective]
  constructor
  · intro h j hj
    apply (bool_eq_iff _ _).mp
    rw [Nat.testBit_div_two]
    by_cases hlt:j+1<2*K
    · rw [← row_bits_eq _ _ _ _ hlt]
      have hp := h j hj.le hj.ne
      have hh := Iff.intro hp.1 (fun hh=>hp.2 hh.1.1 hh.1.2 hh.2)
      exact hh.trans (by simp [show j+1≤2*K by omega,ne_of_lt hlt])
    · have hfalse : (val K (S 0) X).testBit (j+1)=false :=
        Nat.testBit_eq_false_of_lt ((val_bound _ _ _).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hfalse]
      have hp := h j hj.le hj.ne
      have hh := Iff.intro hp.1 (fun hh=>hp.2 hh.1.1 hh.1.2 hh.2)
      rw [hh]
      simp
      omega
  · intro h j hle hne
    have hj : j<2*K := by omega
    have hh := h j hj
    rw [Nat.testBit_div_two] at hh
    by_cases hlt:j+1<2*K
    · rw [← row_bits_eq _ _ _ _ hlt] at hh
      simp [hh,show j+1≤2*K by omega,ne_of_lt hlt]
    · have hfalse : (val K (S 0) X).testBit (j+1)=false :=
        Nat.testBit_eq_false_of_lt ((val_bound _ _ _).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hh,hfalse]
      simp
      omega


#print axioms eval_opHalf
end ATG.PaperIVSeries1083.Gate
