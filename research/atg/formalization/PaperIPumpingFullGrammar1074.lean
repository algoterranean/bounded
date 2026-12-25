import PaperIPumpingGrammarCheck1074

namespace ATG.PaperIPumpingFullGrammar1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarPhysicalRows ATG.GrammarWholeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATG.PaperIPumpingGrammarCheck1074 ATG.PaperIPumpingRuleRows1074 ATG.PaperIPumpingRecord1074
open ATG.PaperIPumpingFields1074 ATG.PaperIPumpingRaw1074 ATG.PaperIPumpingRawExact1074
open ATG.PaperIPumpingWidth1073 ATGPaperIIIPureBitLength ATGPaperIIICNExponent

def nEnv (M : Model) (J q w z : M.Num) : NEnv M :=
  fun i=>if i=0 then q else if i=1 then w else if i=2 then rows M J else if i=3 then M.zero else z
def sEnv (M : Model) (D G W : M.Str) : SEnv M := fun i=>if i=0 then D else if i=1 then G else W

theorem fullGrammar_create (M : Model) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
    (J : M.Num) (hJ : M.le M.one J) :
    ∃ q w z : M.Num,∃ D G W : M.Str,
      q=suc M J ∧ Rel M cnExp ss w z ∧ strict M M.zero w ∧ strict M q z ∧
      M.length G=suc M (startM M q w (rows M J)) ∧
      FieldSem M ss D J q w z ∧ RawSem M D G J q w ∧
      Eval M (nEnv M J q w z) (sEnv M D G W) fullGrammarMatrix := by
  let A:=basic_facts M HV ss
  let q:=suc M J
  have hq : M.le M.one q := le_suc A _ _ hJ
  obtain ⟨w,z,W,hpow,hwidth⟩ := width_create M HV ss q hq
  have hExtract := hwidth
  simp only [ATG.GrammarWidth.widthMatrix,V0.lt,Eval,evalTerm] at hExtract
  have hw : strict M M.zero w := hExtract.2.1
  have hz : strict M q z := hExtract.2.2.1
  obtain ⟨D,hD⟩ := field_create A HV ss J q w z hJ rfl hw
  obtain ⟨G,hG,hRaw⟩ := raw_create A HV ss D J q w hJ rfl
  have hMatrix := grammarMatrix_construct A HV ss D G J q w z hJ rfl hpow hz hG hD hRaw
  refine ⟨q,w,z,D,G,W,rfl,hpow,hw,hz,hG,hD,hRaw,?_⟩
  simp only [fullGrammarMatrix,Eval,eval_subBound]
  have hn1 : subNEnv M (nEnv M J q w z) (sEnv M D G W)
      (args (.var 0) (.var 1) (.var 4) (.var 4)) =
      (fun i=>if i=0 then q else if i=1 then w else z) := by
    funext i
    by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;>
      simp [subNEnv,args,nEnv,evalTerm,h0,h1,h2]
  have hn2 : subNEnv M (nEnv M J q w z) (sEnv M D G W)
      (args (.var 0) (.var 1) (.var 2) (.var 3)) = env M q w (rows M J) M.zero := by
    funext i
    by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;>
      simp [subNEnv,args,nEnv,env,evalTerm,h0,h1,h2]
  have hs1 : subSEnv M (sEnv M D G W) (fun _=>2)=(fun _=>W) := rfl
  have hs2 : subSEnv M (sEnv M D G W) (fun i=>if i=0 then 0 else 1)=str M D G := by
    funext i; by_cases h : i=0 <;> simp [subSEnv,sEnv,str,h,Function.comp_def]
  rw [hn1,hn2,hs1,hs2]
  exact ⟨hwidth,hMatrix⟩

#print axioms fullGrammar_create
end ATG.PaperIPumpingFullGrammar1074
