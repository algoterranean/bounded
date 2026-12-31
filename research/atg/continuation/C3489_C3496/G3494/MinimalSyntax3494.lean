import ClockCrop3494
import UpTo3494
namespace G3494
open G3446 ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar ATG.PaperII.BinarySharpSAT1071
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def firstClockFormula:Formula:=
  .and clockFormula ((all (free 2) fun i=>imp (lt i (free 2))
    (PaperI.NativeFormula.not (bit (rowAddr (free 1) i (free 1)) 0))) 0)

theorem firstClock_exact (M:Model)(b t d:M.Num)(W:M.Str):
    Eval M (baseEnv M b t d) (fun _=>W) firstClockFormula↔
      ClockRect M b t d W∧∀i,strict M i d→¬CBit M t W i t:=by
  change (Eval M (baseEnv M b t d) (fun _=>W) clockFormula ∧ _)↔_
  rw [clockRect_exact]
  simp only [all,imp,lt,PaperI.NativeFormula.not,bit,rowAddr,free,add,mul,succ,one,
    Eval,evalTerm,push,baseEnv,strict,CBit,caddr,ATGPaperIIIV0Arith.suc]
  constructor <;> rintro ⟨h,g⟩ <;> refine ⟨h,?_⟩
  · intro i hi;exact g i hi.1 hi
  · intro i hi h';exact g i h'

def EarliestI (M:Model)(v:Bool)(E F:M.Str)(d:M.Num):Prop:=
  ∃t q b n:M.Num,∃Z W:M.Str,
    Eval M (terminalNums M q b n t) (terminalStrings M E F Z) (PaperI.TerminalFormula.firstRecord v)∧
    Eval M (clockNums M n t d) (fun _=>W) firstClockFormula

theorem earliest_upto_equiv (M:Model)(HV:Satisfies M V0.Axiom)(v:Bool)(E F:M.Str)(D:M.Num):
    (∃d,M.le d D∧EarliestI M v E F d)↔ClockedTerminalI M v E F D:=by
  constructor
  · rintro ⟨d,hd,t,q,b,n,Z,W,ht,hc⟩
    apply actual_clocked_monotone M HV d D E F v hd
    exact ⟨t,q,b,n,Z,W,ht,hc.1⟩
  · rintro ⟨t,q,b,n,Z,W,ht,hc⟩
    obtain ⟨i,hi,W',hW,hmin⟩:=minimal_clock M HV _ _ _ W ((clockRect_clockNums M n t D W).mp hc)
    exact ⟨i,hi,t,q,b,n,Z,W',ht,(firstClock_exact M _ _ _ _).mpr ⟨hW,hmin⟩⟩

-- A literal alternative with the same actual terminal record syntax,
-- local earliest threshold crossing and an existential degree ≤D.
def earliestFull (v:Bool):FullFormula:=
  .someN (.someN (.someN (.someN (.someS (.someS (.and
    (.bounded (subBound (fun i=>if i=0 then .var 2 else if i=1 then .var 1 else if i=2 then .var 0 else .var 3)
      (fun i=>if i=0 then 3 else if i=1 then 1 else 2)
      (PaperI.TerminalFormula.firstRecord v)))
    (.bounded (subBound (fun i=>if i=0 then .add (.var 0) (PaperI.PrefixAcquire.C 2) else if i=1 then .var 3 else .var 4)
      (fun _=>0) firstClockFormula))))))))

theorem earliestFull_exact (M:Model)(n:NEnv M)(s:SEnv M)(v:Bool):
    FullFormula.Holds M n s (earliestFull v)↔EarliestI M v (s 1) (s 0) (n 0):=by
  unfold earliestFull EarliestI
  simp only [FullFormula.Holds,eval_subBound]
  constructor <;> rintro ⟨t,q,b,m,Z,W,h,hclock⟩ <;> refine ⟨t,q,b,m,Z,W,?_,?_⟩
  all_goals
    have hn : subNEnv M (push m (push b (push q (push t n)))) (push W (push Z s))
      (fun i=>if i=0 then .var 2 else if i=1 then .var 1 else if i=2 then .var 0 else .var 3)=terminalNums M q b m t := by
      funext i
      unfold terminalNums
      by_cases h0:i=0
      · simp [subNEnv,evalTerm,push,h0]
      · by_cases h1:i=1
        · simp [subNEnv,evalTerm,push,h0,h1]
        · by_cases h2:i=2 <;> simp [subNEnv,evalTerm,push,h0,h1,h2]
    have hs : subSEnv M (push W (push Z s)) (fun i=>if i=0 then 3 else if i=1 then 1 else 2)=terminalStrings M (s 1) (s 0) Z := by
      funext i;unfold terminalStrings
      by_cases h0:i=0
      · simp [subSEnv,Function.comp_def,push,h0]
      · by_cases h1:i=1 <;> simp [subSEnv,Function.comp_def,push,h0,h1]
    have hcn : subNEnv M (push m (push b (push q (push t n)))) (push W (push Z s))
      (fun i=>if i=0 then .add (.var 0) (PaperI.PrefixAcquire.C 2) else if i=1 then .var 3 else .var 4)=clockNums M m t (n 0) := by
      funext i
      unfold clockNums
      by_cases h0:i=0
      · simp [subNEnv,evalTerm,push,h0,ATGPaperIIIModEntail.evalNatTerm_generic];rfl
      · by_cases h1:i=1 <;> simp [subNEnv,evalTerm,push,h0,h1]
    have hcs : subSEnv M (push W (push Z s)) (fun _=>0)=(fun _=>W) := by funext i;rfl
    first | simpa [hn,hs] using h | simpa [hcn,hcs] using hclock

def earliestUpToFull (v:Bool):FullFormula:=
  .someN (.and (.bounded (.le (.var 0) (.var 1))) (earliestFull v))

theorem earliestUpTo_exact (M:Model)(HV:Satisfies M V0.Axiom)(n:NEnv M)(s:SEnv M)(v:Bool):
    FullFormula.Holds M n s (earliestUpToFull v)↔ClockedTerminalI M v (s 1) (s 0) (n 0):=by
  simp only [earliestUpToFull,FullFormula.Holds,earliestFull_exact,Eval,evalTerm,push]
  exact earliest_upto_equiv M HV v (s 1) (s 0) (n 0)

def EarliestD:FullFormula:=
  .someS (.someN (.and (.bounded (.le .one (.var 0))) (.and validDecCodeFull
    (.allS (.implies (.bounded markedFormula)
      (.or (.and (earliestUpToFull true) ordinaryRawSatFull)
        (.and (earliestUpToFull false) (.not ordinaryRawSatFull))))))))

def BinaryEarliest:Form 0:=closed EarliestD

theorem earliest_D_formula (M:Model)(HV:Satisfies M V0.Axiom)(n:NEnv M)(s:SEnv M):
    FullFormula.Holds M n s EarliestD↔FullFormula.Holds M n s OrdinaryTDecFormula:=by
  simp only [EarliestD,OrdinaryTDecFormula,FullFormula.Holds,earliestUpTo_exact M HV,clockedTerminalFull_semI]

theorem binary_earliest_equiv {P:Structure}(H:SmallFacts P)(HV:Satisfies (lenModel P H) V0.Axiom):
    ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryEarliest↔ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryTDec:=by
  unfold BinaryEarliest BinaryTDec
  exact (literal_closed_exact P H _).trans ((earliest_D_formula _ HV _ _).trans (literal_closed_exact P H _).symm)

#print axioms firstClock_exact
#print axioms earliest_upto_equiv
#print axioms earliestFull_exact
#print axioms earliestUpTo_exact
#print axioms earliest_D_formula
#print axioms binary_earliest_equiv
end G3494
