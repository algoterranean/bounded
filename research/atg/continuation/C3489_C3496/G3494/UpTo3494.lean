import ClockPad3494
import ExactInvariance3486
namespace G3494
open G3446 G3486 ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.PrefixInternal PaperI.PrefixAcquire
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar ATG.PaperII.BinarySharpSAT1071
set_option maxHeartbeats 3000000

theorem actual_clocked_monotone (M:Model)(HV:Satisfies M V0.Axiom)(d D:M.Num)
    (E F:M.Str)(v:Bool)(hd:M.le d D)(h:ClockedTerminalI M v E F d):
    ClockedTerminalI M v E F D:=by
  obtain ⟨t,q,b,n,W,K,ht,hc⟩:=h
  let s:SEnv M:=fun _=>F
  let B:=basic_facts M HV s
  have hbase:M.le M.one (M.add n (nv M 2)):=by
    have hn:M.le M.one (nv M 2):=by rw [←nv_one B HV s];exact nv_le B 1 2 (by decide)
    exact le_trans B HV s _ _ _ hn (by rw [add_comm B HV s];exact B.B8 _ _)
  obtain ⟨K',hk⟩:=clock_extend M HV _ _ _ _ K hbase hd ((clockRect_clockNums M n t d K).mp hc)
  exact ⟨t,q,b,n,W,K',ht,(clockRect_clockNums M n t D K').mpr hk⟩

def UpToI (M:Model)(v:Bool)(E F:M.Str)(D:M.Num):Prop:=
  ∃d:M.Num,M.le d D∧ClockedTerminalI M v E F d

theorem actual_upto_equiv (M:Model)(HV:Satisfies M V0.Axiom)(D:M.Num)(v:Bool)(E F:M.Str):
    UpToI M v E F D↔ClockedTerminalI M v E F D:=by
  constructor
  · rintro ⟨d,hd,h⟩;exact actual_clocked_monotone M HV d D E F v hd h
  · intro h
    exact ⟨D,le_refl (basic_facts M HV (fun _=>F)) _,h⟩

def uptoFull (v:Bool):FullFormula:=
  .someN (.and (.bounded (.le (.var 0) (.var 1))) (clockedTerminalFull v))

theorem uptoFull_exact (M:Model)(n:NEnv M)(s:SEnv M)(v:Bool):
    FullFormula.Holds M n s (uptoFull v)↔UpToI M v (s 1) (s 0) (n 0):=by
  simp only [uptoFull,FullFormula.Holds,UpToI,clockedTerminalFull_semI,Eval,evalTerm,push]

-- New literal syntax: local proof may use any shorter exponent.
-- The global degree is still internally quantified and shared.
def UpToD:FullFormula:=
  .someS (.someN (.and (.bounded (.le .one (.var 0))) (.and validDecCodeFull
    (.allS (.implies (.bounded markedFormula)
      (.or (.and (uptoFull true) ordinaryRawSatFull)
        (.and (uptoFull false) (.not ordinaryRawSatFull))))))))

theorem upto_D_formula (M:Model)(HV:Satisfies M V0.Axiom)(n:NEnv M)(s:SEnv M):
    FullFormula.Holds M n s UpToD↔FullFormula.Holds M n s OrdinaryTDecFormula:=by
  simp only [UpToD,OrdinaryTDecFormula,FullFormula.Holds,uptoFull_exact,
    actual_upto_equiv M HV,clockedTerminalFull_semI]

def BinaryUpToD:Form 0:=closed UpToD

theorem binary_upto_equiv {P:Structure}(H:SmallFacts P)(HV:Satisfies (lenModel P H) V0.Axiom):
    ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryUpToD↔ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryTDec:=by
  unfold BinaryUpToD BinaryTDec
  exact (literal_closed_exact P H _).trans ((upto_D_formula _ HV _ _).trans (literal_closed_exact P H _).symm)

#print axioms actual_clocked_monotone
#print axioms actual_upto_equiv
#print axioms uptoFull_exact
#print axioms upto_D_formula
#print axioms binary_upto_equiv
end G3494
