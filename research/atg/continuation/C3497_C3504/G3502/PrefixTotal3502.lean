import Append3502
namespace G3502
open G3494 ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.PrefixInternal
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

-- One standard syntactic fragment of Sigma^B_1-IND: a single bounded
-- existential string and fixed bounded-number matrix with its bound term.
-- This is an explicit model property, not claimed from V0.
def SigmaOneInd (M:Model):Prop:=
  ∀(p:Formula)(L:NTerm)(n:NEnv M)(s:SEnv M),
    let X := fun i:M.Num=>∃W:M.Str,M.le (M.length W) (evalTerm M (push i n) s L)∧
      Eval M (push i n) (push W s) p
    X M.zero→(∀i,X i→X (suc M i))→∀i,X i

def prefixAt : Formula :=
  subBound (fun i=>if i=0 then .var 1 else if i=1 then .var 2 else .var 0) id prefixFormula
def prefixLimit : NTerm:=.add (.mul (.add (.var 0) .one) (.add (.var 2) .one)) .one
def btEnv (M:Model)(b t:M.Num):NEnv M:=fun i=>if i=0 then b else t

theorem prefix_exact_env (M:Model)(b t d:M.Num)(s:SEnv M):
    Eval M (baseEnv M b t d) s prefixFormula↔PrefixClock M b t d (s 0):=by
  simp only [prefixFormula,baseEnv,PrefixClock,RowSpec,StepSpec,CBit,caddr,carea,Recurrence,
    Eval,evalTerm,push,all,existsN,rowAddr,free,len,eq,le,lt,bit,PaperI.NativeFormula.and,
    PaperI.NativeFormula.or,imp,iff,PaperI.NativeFormula.not,
    add,mul,zero,one,succ,ATGPaperIIIV0Arith.suc,strict,and_imp]
  constructor <;> rintro ⟨h1,h2,h3,h4,h6,h7⟩ <;> refine ⟨h1,h2,h3,h4,?_,?_⟩
  · intro i hi; obtain ⟨v,hv,hj⟩:=h6 i hi
    exact ⟨v,hv,fun j hj' => ⟨(hj j hj').1,(hj j hj').2⟩⟩
  · intro i hi hle hn u hu v hv hbu hbv;exact h7 i hi hle hn u hu v hv hbu hbv
  · intro i hi; obtain ⟨v,hv,hj⟩:=h6 i hi
    exact ⟨v,hv,fun j hj' => ⟨(hj j hj').mp,(hj j hj').mpr⟩⟩
  · intro i hi hle hn u hu v hv hbu hbv;exact h7 i hi hle hn u hu v hv hbu hbv

theorem prefixAt_exact (M:Model)(b t d:M.Num)(X W:M.Str):
    Eval M (push d (btEnv M b t)) (push W (fun _=>X)) prefixAt↔PrefixClock M b t d W:=by
  unfold prefixAt
  rw [eval_subBound]
  have hn:subNEnv M (push d (btEnv M b t)) (push W (fun _=>X))
      (fun i=>if i=0 then .var 1 else if i=1 then .var 2 else .var 0)=baseEnv M b t d:=by
    funext i;by_cases h0:i=0
    · simp [subNEnv,evalTerm,btEnv,baseEnv,push,h0]
    · by_cases h1:i=1 <;> simp [subNEnv,evalTerm,btEnv,baseEnv,push,h0,h1]
  rw [hn]
  exact prefix_exact_env M b t d _

theorem prefix_total (M:Model)(HV:Satisfies M V0.Axiom)(HI:SigmaOneInd M)
    (b t d:M.Num)(ht:M.le M.one t)(X:M.Str):∃W:M.Str,PrefixClock M b t d W:=by
  let s:SEnv M:=fun _=>X
  let F:=basic_facts M HV s
  have hs (i:M.Num): (∃W:M.Str,M.le (M.length W) (evalTerm M (push i (btEnv M b t)) s prefixLimit)∧
      Eval M (push i (btEnv M b t)) (push W s) prefixAt)↔∃W:M.Str,PrefixClock M b t i W:=by
    constructor
    · rintro ⟨W,_,hW⟩;exact ⟨W,(prefixAt_exact M b t i X W).mp hW⟩
    · rintro ⟨W,hW⟩
      refine ⟨W,?_,(prefixAt_exact M b t i X W).mpr hW⟩
      change M.le (M.length W) (suc M (carea M t i))
      rw [hW.1];exact le_refl F _
  have h0:∃W:M.Str,PrefixClock M b t M.zero W:=prefix_zero M HV b t ht X
  have hstep (i:M.Num)(h:∃W:M.Str,PrefixClock M b t i W):
      ∃W:M.Str,PrefixClock M b t (suc M i) W :=by
    obtain ⟨W,hW⟩:=h;exact prefix_extend_one M HV b t i W hW
  have hall:=HI prefixAt prefixLimit (btEnv M b t) s ((hs _).mpr h0)
    (fun i hi=>(hs _).mpr (hstep i ((hs _).mp hi)))
  exact (hs d).mp (hall d)

#print axioms prefix_exact_env
#print axioms prefixAt_exact
#print axioms prefix_total
end G3502
