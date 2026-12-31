import MinimalSyntax3494

namespace G3502
open G3494 ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.ActualDecisionSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def RowSpec (M:Model)(t d:M.Num)(W:M.Str):Prop:=
  ∀i,M.le i d→∃v,M.le v t∧∀j,M.le j t→(CBit M t W i j↔j=v)

def StepSpec (M:Model)(b t d:M.Num)(W:M.Str):Prop:=
  ∀i,M.le i d→strict M i d→∀u,M.le u t→∀v,M.le v t→
    CBit M t W i u→CBit M t W (suc M i) v→Recurrence M b t u v

def PrefixClock (M:Model)(b t d:M.Num)(W:M.Str):Prop:=
  M.length W=suc M (carea M t d)∧M.bit (carea M t d) W∧M.le M.one t∧
  CBit M t W M.zero M.one∧RowSpec M t d W∧StepSpec M b t d W

-- Actual old syntax, deliberately no final-row-equals-cap requirement.
def prefixFormula : Formula :=
  let b := free 0
  let τ := free 1
  let d := free 2
  let area := mul (succ d) (succ τ)
  (PaperI.NativeFormula.and (eq (len 0) (succ area))
    (PaperI.NativeFormula.and (bit area 0)
      (PaperI.NativeFormula.and (le one τ)
        (PaperI.NativeFormula.and (bit (rowAddr τ zero one) 0)
            (PaperI.NativeFormula.and
              (all d fun i => existsN τ fun v =>
                all τ fun j => iff (bit (rowAddr τ i j) 0) (eq j v))
              (all d fun i => imp (lt i d)
                (all τ fun u => all τ fun v =>
                  imp (PaperI.NativeFormula.and (bit (rowAddr τ i u) 0) (bit (rowAddr τ (succ i) v) 0))
                    (PaperI.NativeFormula.or (PaperI.NativeFormula.and (le (mul b u) τ) (eq v (mul b u)))
                        (PaperI.NativeFormula.and (le τ (mul b u)) (eq v τ)))))))))) 0

theorem prefix_exact (M:Model)(b t d:M.Num)(W:M.Str):
    Eval M (baseEnv M b t d) (fun _=>W) prefixFormula↔PrefixClock M b t d W:=by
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

theorem rect_prefix (M:Model)(b t d:M.Num)(W:M.Str):
    ClockRect M b t d W↔PrefixClock M b t d W∧CBit M t W d t:=by
  constructor
  · rintro ⟨hl,hm,ht,hs,he,hr,hstep⟩;exact ⟨⟨hl,hm,ht,hs,hr,hstep⟩,he⟩
  · rintro ⟨⟨hl,hm,ht,hs,hr,hstep⟩,he⟩;exact ⟨hl,hm,ht,hs,he,hr,hstep⟩

theorem row_unique (M:Model)(t d:M.Num)(W:M.Str)(h:RowSpec M t d W)
    (i u v:M.Num)(hi:M.le i d)(hu:M.le u t)(hv:M.le v t)
    (hbu:CBit M t W i u)(hbv:CBit M t W i v):u=v:=by
  obtain ⟨x,_,hrow⟩:=h i hi
  exact ((hrow u hu).mp hbu).trans ((hrow v hv).mp hbv).symm

#print axioms prefix_exact
#print axioms rect_prefix
#print axioms row_unique
end G3502
