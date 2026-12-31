import RecordBounds3486
import PaperIIIV0MoreArith
namespace G3494
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.ActualDecisionSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def caddr (M:Model)(t i j:M.Num):M.Num:=M.add (M.mul i (suc M t)) j
def carea (M:Model)(t d:M.Num):M.Num:=M.mul (suc M d) (suc M t)
def CBit (M:Model)(t:M.Num)(W:M.Str)(i j:M.Num):Prop:=M.bit (caddr M t i j) W

def Recurrence (M:Model)(b t u v:M.Num):Prop:=
  (M.le (M.mul b u) t∧v=M.mul b u)∨(M.le t (M.mul b u)∧v=t)

def ClockRect (M:Model)(b t d:M.Num)(W:M.Str):Prop:=
  M.length W=suc M (carea M t d) ∧ M.bit (carea M t d) W ∧ M.le M.one t ∧
  CBit M t W M.zero M.one ∧ CBit M t W d t ∧
  (∀i,M.le i d→∃v,M.le v t∧∀j,M.le j t→(CBit M t W i j↔j=v)) ∧
  (∀i,M.le i d→strict M i d→∀u,M.le u t→∀v,M.le v t→
    CBit M t W i u→CBit M t W (suc M i) v→Recurrence M b t u v)

def baseEnv (M:Model)(b t d:M.Num):NEnv M:=fun i=>if i=0 then b else if i=1 then t else d

theorem clockRect_exact (M:Model)(b t d:M.Num)(W:M.Str):
    Eval M (baseEnv M b t d) (fun _=>W) clockFormula↔ClockRect M b t d W:=by
  simp only [clockFormula,baseEnv,ClockRect,CBit,caddr,carea,Recurrence,
    Eval,evalTerm,push,all,existsN,rowAddr,free,len,eq,le,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,imp,iff,PaperI.NativeFormula.not,
    add,mul,zero,one,succ,ATGPaperIIIV0Arith.suc,strict,and_imp]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩ <;> refine ⟨h1,h2,h3,h4,h5,?_,?_⟩
  · intro i hi; obtain ⟨v,hv,hj⟩:=h6 i hi
    exact ⟨v,hv,fun j hj' => ⟨(hj j hj').1,(hj j hj').2⟩⟩
  · intro i hi hle hn u hu v hv hbu hbv
    exact h7 i hi hle hn u hu v hv hbu hbv
  · intro i hi; obtain ⟨v,hv,hj⟩:=h6 i hi
    exact ⟨v,hv,fun j hj' => ⟨(hj j hj').mp,(hj j hj').mpr⟩⟩
  · intro i hi hle hn u hu v hv hbu hbv
    exact h7 i hi hle hn u hu v hv hbu hbv

theorem clockRect_clockNums (M:Model)(n t d:M.Num)(W:M.Str):
    Eval M (clockNums M n t d) (fun _=>W) clockFormula↔ClockRect M (M.add n (nv M 2)) t d W :=
  clockRect_exact M _ _ _ _

#print axioms clockRect_exact
#print axioms clockRect_clockNums
end G3494
