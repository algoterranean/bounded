import PaperIPumpingRecord1074

namespace ATG.PaperIPumpingGrammarCheck1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarWholeFormula ATG.GrammarPhysicalRows
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATG.PaperIPumpingRuleRows1074 ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingFields1074
open ATG.PaperIPumpingRaw1074 ATG.PaperIPumpingRawExact1074 ATG.PaperIPumpingRecord1074
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent

def env (M : Model) (q w m e : M.Num) : NEnv M :=
  fun i=>if i=0 then q else if i=1 then w else if i=2 then m else e
def str (M : Model) (D G : M.Str) : SEnv M := fun i=>if i=0 then D else G

variable {M : Model} (A : BasicFacts M) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
include A HV ss

theorem record_construct (D G : M.Str) (J q w z r : M.Num)
    (hJ : M.le M.one J) (hq : q=suc M J) (hpow : Rel M cnExp ss w z)
    (hz : strict M q z) (hG : M.length G=suc M (startM M q w (rows M J)))
    (HD : FieldSem M ss D J q w z) (HG : RawSem M D G J q w)
    (hr : strict M r (rows M J)) :
    Eval M (env M q w M.zero r) (str M D G) recordMatrix := by
  obtain ⟨a,b,g,h⟩ := data_total A HV ss J r hJ hr
  have hb := data_bounds A HV ss J r a b g hJ h
  have haQ : strict M a q := hq.symm ▸ (A.B11 _ _).mp hb.1
  have hbQ : strict M b q := hq.symm ▸ (A.B11 _ _).mp hb.2.1
  have f0 : M.le M.zero (twoM M) := A.B9 _
  have f1 : M.le M.one (twoM M) := A.B8 _ _
  have f2 : M.le (twoM M) (twoM M) := le_refl A _
  have P0 := packed_construct A HV ss D G J q w z r a b g M.zero a hJ hq hpow hz hG HD HG hr h f0 (Or.inl ⟨rfl,rfl⟩)
  have P1 := packed_construct A HV ss D G J q w z r a b g M.one b hJ hq hpow hz hG HD HG hr h f1 (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have P2 := packed_construct A HV ss D G J q w z r a b g (twoM M) b hJ hq hpow hz hG HD HG hr h f2 (Or.inr (Or.inr ⟨rfl,rfl⟩))
  have htag := raw_tag A HV ss D G J q w r a b g hJ HG hr h
  have hend := raw_end_false A HV ss D G J q w r HG hr
  simp only [recordMatrix,Eval,V0.lt,fieldAt_eval,offsetT,startT,endT,strideT,two,three,
    evalTerm,push,env,str,Nat.one_ne_zero,if_pos,if_false]
  refine ⟨a,haQ.1,b,hbQ.1,b,hbQ.1,haQ,P0,P1,P2,?_⟩
  rcases hb.2.2 with h0|h1
  · have hnot : ¬M.bit (startM M q w r) G := fun hb=> (one_positive A HV ss).2 (h0.symm.trans (htag.mp hb))
    have hb0 := (data_terminal A HV ss J r a b g h h0).2
    exact Or.inr ⟨hnot,hb0,hb0⟩
  · exact Or.inl ⟨htag.mpr h1,hbQ,hbQ,hend,Or.inl rfl⟩

theorem header_construct (D G : M.Str) (J q w : M.Num)
    (hq : strict M M.zero q) (hG : M.length G=suc M (startM M q w (rows M J)))
    (HG : RawSem M D G J q w) :
    Eval M (env M q w (rows M J) M.zero) (str M D G) headerMatrix := by
  have hq0 := header_false A HV ss D G J q w q HG (le_refl A _) (q_before_base A HV ss q)
  have hq1 : strict M (suc M q) (M.add q (twoM M)) :=
    add_strict_left A HV ss _ _ _ ((A.B11 _ _).mp (le_refl A M.one))
  have hq1' := header_false A HV ss D G J q w (suc M q) HG (le_suc A _ _ (le_refl A _)) hq1
  simp only [headerMatrix,V0.lt,V0.iffB,Eval,startT,strideT,two,three,evalTerm,push,env,str,
    Nat.one_ne_zero,if_pos,if_false]
  exact ⟨hq,A.B9 _,hG,fun i hi hi'=> (HG i).mpr (Or.inl hi'),hq0,
    ⟨fun h=>False.elim (hq1' h),fun h=>False.elim ((one_positive A HV ss).2 h)⟩,
    (HG _).mpr (Or.inr (Or.inl rfl))⟩

theorem grammarMatrix_construct (D G : M.Str) (J q w z : M.Num)
    (hJ : M.le M.one J) (hq : q=suc M J) (hpow : Rel M cnExp ss w z)
    (hz : strict M q z) (hG : M.length G=suc M (startM M q w (rows M J)))
    (HD : FieldSem M ss D J q w z) (HG : RawSem M D G J q w) :
    Eval M (env M q w (rows M J) M.zero) (str M D G) grammarMatrix := by
  simp only [grammarMatrix,Eval,V0.lt]
  refine ⟨header_construct A HV ss D G J q w ⟨A.B9 _,fun h=>A.B1 J (hq.symm.trans h.symm)⟩ hG HG,?_⟩
  intro r hr hr'
  rw [eval_subBound]
  have hn : subNEnv M (push r (env M q w (rows M J) M.zero)) (str M D G)
      (args (.var 1) (.var 2) (.var 4) (.var 0))=env M q w M.zero r := by
    funext i
    by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;>
      simp [subNEnv,args,env,evalTerm,push,h0,h1,h2]
  rw [hn]
  exact record_construct A HV ss D G J q w z r hJ hq hpow hz hG HD HG hr'

#print axioms record_construct
#print axioms header_construct
#print axioms grammarMatrix_construct
end ATG.PaperIPumpingGrammarCheck1074
