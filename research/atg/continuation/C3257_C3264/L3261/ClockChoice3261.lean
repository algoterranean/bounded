import TerminalChoice3261
namespace ATG.PAResearch.L3261
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem clippedClock3261(q b n t T e Z F d:A.α)(v:Bool)
    (h:Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M e Z F) (firstRecord v))
    (hp:PowGraph A P (A.add n (twoA A)) d T)(ht:leP A t T):
    NumericTerminal A P v e F d:=by
  apply (numeric_terminal_exact A P v e F d).mpr
  apply (actual_terminal_iff_power A P v e F d).mpr
  refine ⟨t,q,b,n,Z,?_,T,hp,ht⟩
  apply (formula_local _ (firstRecord_scoped v) _ _).mp h
  all_goals intro i hi <;> interval_cases i <;> rfl

include P in
theorem actualClockChoice3261(q b n e R F d:A.α)
    (h:Static3229 A P q b e R)(hF:(M).length F=A.succ n):
    ∃T W,PowGraph A P (A.add n (twoA A)) d T∧PrefixGood3253 A P q b n T T e W F∧
      ((∀i,leP A i T→LiveAt3261 A P q b n T W i)∨
      ∃t v Z,leP A t T∧
        Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M e Z F) (firstRecord v)∧
        CropAgreement3261 A P q b n T t W Z∧NumericTerminal A P v e F d):=by
  obtain ⟨T,hT,_⟩:=pow_graph_total_unique A P (A.add n (twoA A)) d
  obtain ⟨W,hW⟩:=prefixTotal3253 A P q b n T e R F h hF
  refine ⟨T,W,hT,hW,?_⟩
  rcases terminalChoice3261 A P q b n T e W F hW with ht|⟨t,v,Z,ht,hZ,hcrop⟩
  · exact Or.inl ht
  · exact Or.inr ⟨t,v,Z,ht,hZ,hcrop,clippedClock3261 A P q b n t T e Z F d v hZ hT ht⟩
#print axioms clippedClock3261
#print axioms actualClockChoice3261
end ATG.PAResearch.L3261
