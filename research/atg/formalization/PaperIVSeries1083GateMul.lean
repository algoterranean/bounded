import PaperIVSeries1083GateMore
namespace ATG.PaperIVSeries1083.Gate
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATG.PaperIVSeries1082.Word
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem eval_opAdd_value (n : NEnv listModel) (S : SEnv listModel) (k x y z c : E) (d : Nat)
    (h : Eval listModel n S (opAdd k x y z c d)) :
    val (ev n S k d) (S 0) (ev n S x d)+val (ev n S k d) (S 0) (ev n S y d)=
      val (ev n S k d) (S 0) (ev n S z d) := by
  obtain ⟨h0,hk,hh⟩ := (eval_opAdd _ _ _ _ _ _ _ _).mp h
  simpa [val,h0,hk] using addLocal_sound _ _ _ _ _ hh

theorem eval_opMul_value (n : NEnv listModel) (S : SEnv listModel) (k x y z aux : E) (d : Nat)
    (hx : val (ev n S k d) (S 0) (ev n S x d)<2^(ev n S k d))
    (hy : val (ev n S k d) (S 0) (ev n S y d)<2^(ev n S k d))
    (h : Eval listModel n S (opMul k x y z aux d)) :
      val (ev n S k d) (S 0) (ev n S z d)=
        val (ev n S k d) (S 0) (ev n S x d)*val (ev n S k d) (S 0) (ev n S y d) := by
  let K:=ev n S k d
  let X:=ev n S x d
  let Y:=ev n S y d
  let A:=ev n S aux d
  change Eval listModel n S (sub6 mulFormula k x y aux (add aux (succ k)) (add aux (succ (twice k))) d) ∧
      Eval listModel n S (opEqual k z (add aux k) d) at h
  obtain ⟨hm,he⟩:=h
  have hEq := (eval_opEqual _ _ _ _ _ _).mp he
  rw [sub6,eval_subBound] at hm
  have hn :
    subNEnv listModel n S (fun i=>(if i=0 then k else if i=1 then x else if i=2 then y
      else if i=3 then aux else if i=4 then add aux (succ k) else add aux (succ (twice k))) d) =
      mulEnv K X Y A (A+K+1) (A+2*K+1) := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> by_cases h2:i=2 <;> by_cases h3:i=3 <;> by_cases h4:i=4 <;>
      simp [subNEnv,mulEnv,ev,add,succ,one,twice,evalTerm,listModel,K,X,Y,A,h0,h1,h2,h3,h4] <;> omega
  rw [hn] at hm
  have hf : Eval listModel (mulEnv K X Y A (A+K+1) (A+2*K+1)) (fun _=>S 0) mulFormula := by
    apply (formula_local mulFormula (k:=6) (l:=1) ?_ ?_ ?_).mp hm
    · simp [mulFormula,mulRowsF,insertAdd,subBound,addFormula,addRowsF,bitF,xor3F,xorF,majF,
      imp,iff,PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,bit,lt,eq,free,
      zero,one,succ,mul,add,all,existsN,formulaScoped,termScoped,subTerm,liftNN,renameTerm]
    · intro i hi; rfl
    · intro i hi
      have h0:i=0 := by omega
      simp [subSEnv,h0]
  have hs := mul_formula_sound K X Y A (A+K+1) (A+2*K+1) (S 0) hf
  have hsmall (R : Nat) (hh:val K (S 0) R<2^K) :
      value K (readRow (2*K) R (S 0))=val K (S 0) R := by
    have hbits := (small_iff K R (S 0)).mpr hh
    have hpad : value (2*K) (readRow (2*K) R (S 0)) =
        value (K+K) (padded K (readRow (2*K) R (S 0))) := by
      rw [show K+K=2*K by omega]
      apply value_congr
      intro j hj
      by_cases hj':j<K
      · simp [padded,hj']
      · simp [padded,hj',hbits j hj (by omega)]
    rw [value_padded] at hpad
    exact hpad.symm
  rw [hsmall _ hx,hsmall _ hy] at hs
  exact hEq.trans hs

#print axioms eval_opAdd_value
#print axioms eval_opMul_value
end ATG.PaperIVSeries1083.Gate
