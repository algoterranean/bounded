import PANative2525
namespace ATG.PAResearch.L2533
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble PaperI.PrefixInternal PaperI.PrefixAssignment PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.PrefixGeneric ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open Arithmetic (feval)
variable (A : Arithmetic)

theorem actual_suc (P:ModelsPA A) (x:A.α) :
    suc (actual_PA_words A P) x=A.succ x := by
  change A.add x (oneA A)=A.succ x
  exact add_one A (core_of_literal_PA A P) x

theorem actual_marker_sem (P:ModelsPA A)
    (n:NEnv (actual_PA_words A P)) (s:SEnv (actual_PA_words A P)) :
    Eval (actual_PA_words A P) n s markedFormula ↔ MarkedI (actual_PA_words A P) (s 0) := by
  simp only [markedFormula,MarkedI,eval_ex,eval_conj,eval_eqE,eval_bitE,mval_lenI,mval_succ,val_boundVar]
  refine ⟨fun ⟨i,_,he,hb⟩=>⟨i,he,hb⟩,?_⟩
  rintro ⟨i,he,hb⟩
  refine ⟨i,?_,he,hb⟩
  change (actual_PA_words A P).le i ((actual_PA_words A P).length (s 0))
  rw [he,actual_suc]
  exact ⟨oneA A,add_one A (core_of_literal_PA A P) _⟩

theorem actual_named_PA_semantics (P:ModelsPA A) (ρ:A.Env) :
    feval A ρ PA_TDec ↔ OrdinaryTDecI (actual_PA_words A P) := by
  rw [actual_named_PA_model A P]
  unfold OrdinaryTDecFormula OrdinaryTDecI
  simp only [Holds,validDecCodeFull_semI,actual_marker_sem A P,clockedTerminalFull_semI,ordinaryRawSatFull_sem,push,Eval,ATG.TwoSorted.evalTerm]

#print axioms actual_marker_sem
#print axioms actual_named_PA_semantics
end ATG.PAResearch.L2533
