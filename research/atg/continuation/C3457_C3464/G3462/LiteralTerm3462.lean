import Terminal3462
import PaperIActualDecisionSyntax
namespace G3462
open G3446 ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open ATG.PAResearch.NativeDynamic2957 PaperI.ActualDecisionSyntax
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem literalTerminal_env (M:Model)(q b n T:M.Num)(E W F:M.Str)(v:Bool):
    Eval M (terminalNums M q b n T) (terminalStrings M E F W) (firstRecord v) ↔
    Eval M (stepEnvI M q b n T M.zero M.zero) (stringsI M E W F) (firstRecord v):=by
  apply formula_local (firstRecord v) (firstRecord_scoped v)
  · intro j hj;interval_cases j <;> rfl
  · intro j hj;interval_cases j <;> rfl

variable {P:Structure}{M:Model}(B:Bridge P M)(C:SharpContext B)
include C in
theorem actual_TerminalI_sign (O:TraceOrder M)(E F:M.Str)(a v:Bool)
    (h:TerminalI M a E F)(h':TerminalI M v E F):a=v:=by
  obtain ⟨T,q,b,n,W,hW⟩:=h
  obtain ⟨Z,q',b',n',V,hV⟩:=h'
  exact (actual_firstRecord_functionality B C O q b n T q' b' n' Z E W V F a v
    ((literalTerminal_env M q b n T E W F a).mp hW)
    ((literalTerminal_env M q' b' n' Z E V F v).mp hV)).2

include C in
theorem actual_ClockedTerminalI_sign (O:TraceOrder M)(E F:M.Str)(d d':M.Num)(a v:Bool)
    (h:ClockedTerminalI M a E F d)(h':ClockedTerminalI M v E F d'):a=v:=by
  obtain ⟨T,q,b,n,W,_,hW,_⟩:=h
  obtain ⟨Z,q',b',n',V,_,hV,_⟩:=h'
  exact actual_TerminalI_sign B C O E F a v ⟨T,q,b,n,W,hW⟩ ⟨Z,q',b',n',V,hV⟩

#print axioms literalTerminal_env
#print axioms actual_TerminalI_sign
#print axioms actual_ClockedTerminalI_sign
end
end G3462
