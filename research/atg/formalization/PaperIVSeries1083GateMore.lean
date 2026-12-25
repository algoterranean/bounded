import PaperIVSeries1083GateSemantics
namespace ATG.PaperIVSeries1083.Gate
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATG.PaperIVSeries1082.Word
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

theorem row_bits_eq (k r : Nat) (W : List Bool) (j : Nat) (hj:j<2*k) :
    readRow (2*k) r W j=(val k W r).testBit j := by
  have h : value (2*k) (readRow (2*k) r W)=value (2*k) (fun i=>(val k W r).testBit i) :=
    (value_word _ _ (val_bound k r W)).symm
  exact (value_bits_injective _ _ _).mp h j hj

theorem small_iff (k r : Nat) (W : List Bool) :
    (∀ i < 2*k, k ≤ i → readRow (2*k) r W i=false) ↔ val k W r<2^k := by
  constructor
  · intro h
    have he : value (2*k) (readRow (2*k) r W)=value k (readRow (2*k) r W) := by
      calc
        _ = value (k+k) (padded k (readRow (2*k) r W)) := by
          rw [show k+k=2*k by omega]
          apply value_congr
          intro i hi
          by_cases hik:i<k
          · simp [padded,hik]
          · simp [padded,hik,h i hi (by omega)]
        _ = _ := value_padded _ _ _
    rw [val,he]
    exact value_bound _ _
  · intro h i hi hik
    rw [row_bits_eq _ _ _ _ hi]
    exact Nat.testBit_eq_false_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hik))

theorem eval_opSmall (n : NEnv listModel) (S : SEnv listModel) (k x : E) (d : Nat) :
    Eval listModel n S (opSmall k x d) ↔ val (ev n S k d) (S 0) (ev n S x d)<2^(ev n S k d) := by
  rw [opSmall,sub2,eval_subBound,←small_iff]
  let K:=ev n S k d
  let X:=ev n S x d
  simp [opSmallBase,bitF,imp,PaperI.NativeFormula.and,PaperI.NativeFormula.not,bit,lt,le,eq,
    free,succ,one,mul,add,all,Eval,evalTerm,subNEnv,subSEnv,listModel,push,twice,readRow,K,X,ev]
  change (∀ j≤K+K,K≤j → j≤K+K → j≠K+K → readRow (K+K) X (S 0) j=false) ↔
    ∀ j<2*K,K≤j → readRow (2*K) X (S 0) j=false
  rw [show K+K=2*K by omega]
  constructor
  · intro h j hj hk; exact h j hj.le hk hj.le hj.ne
  · intro h j _ hk hj hn; exact h j (by omega) hk

theorem eval_opEven (n : NEnv listModel) (S : SEnv listModel) (k x : E) (d : Nat)
    (hk:0<ev n S k d) :
    Eval listModel n S (opEven k x d) ↔ val (ev n S k d) (S 0) (ev n S x d)%2=0 := by
  rw [opEven,sub2,eval_subBound]
  let K:=ev n S k d
  let X:=ev n S x d
  have he := row_bits_eq K X (S 0) 0 (by dsimp [K];omega)
  change (¬ (S 0).getD (X*(K+K+1)+0) false=true) ↔ val K (S 0) X % 2=0
  rw [show K+K=2*K by omega,←readRow,he,Nat.testBit_zero]
  simp only [decide_eq_true_eq]
  omega

#print axioms row_bits_eq
#print axioms small_iff
#print axioms eval_opSmall
#print axioms eval_opEven
end ATG.PaperIVSeries1083.Gate
