import SourceHorizon3491
import OriginalStep3452
namespace ATG.PAResearch.Z3499
open ATG.PAResearch.Z3491
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.L3253 ATG.PAResearch.L3269 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3452
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Coupling the last actual read tuple/virtual input of the packed
-- source macro to the genuine original firstRecord. The literal
-- selected source row has exactly the terminal destination in the
-- independent source static rank, plus an actual input move and
-- physical next-input position in the original record.
include P in
theorem lastSelected3499(q b n t E R Z U i s h a w0 w1 w2 w3 w4:A.α)(ans:Bool)
 (hsrc:Static3229 A P q b E R)
 (hrec:Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M E Z U) (firstRecord ans))
 (hi:t=A.succ i)(hs:ltP A s q)(hsb:(M).bit (stateAtI M q b n t i s) Z)
 (hh:leP A h (sc M n))(hhb:(M).bit (inputAtI M q b n t i h) Z)
 (ha:inputSymbolI M n h a U)
 (hr0:readI M q b n t i (num M 0) w0 Z)(hr1:readI M q b n t i (num M 1) w1 Z)
 (hr2:readI M q b n t i (num M 2) w2 Z)(hr3:readI M q b n t i (num M 3) w3 Z)
 (hr4:readI M q b n t i (num M 4) w4 Z):
 let r:=scanRowI M s a w0 w1 w2 w3 w4
 destRel3229 A P q b E R r (if ans then q else A.succ q)∧
 ∃mv:Nat, mv<3 ∧ pairAtI M E (actionAtI M q b r (num M 5)) (num M mv)∧
   ∃h',leP A h' (sc M n) ∧ (M).bit (inputAtI M q b n t t h') Z∧
      inputMoveI M h h' (num M mv) (sc M n):=by
 have hlt:ltP A i t:=hi ▸ lt_self_succ A C i
 have hg:=prefixFromTrace3269 A P q b n t E Z U ((firstRecordExact3229 A P q b n t E Z U ans).mp hrec).1
 obtain ⟨hn,hinput,_⟩:=selectedOriginal3452 A P q b n t i Z E U s h a w0 w1 w2 w3 w4
   (hg.shape i (lt_le A _ _ hlt)) ((dynStepExact M q b n t i E Z U).mp (hg.step i hlt))
   hs hsb hh hhb ha hr0 hr1 hr2 hr3 hr4
 refine ⟨lastDestination3491 A P q b n t E R Z U i _ ans hsrc hrec hi hn,?_⟩
 obtain ⟨m,hm,hact,p,hp,hflag,hmove⟩:=hinput
 obtain ⟨mv,hmv,he⟩:=finiteIndex2973 A P m 2 hm
 subst m
 rw [scEq3005 A P,←hi] at hflag
 exact ⟨mv,by omega,hact,p,hp,hflag,hmove⟩

#print axioms lastSelected3499
end ATG.PAResearch.Z3499
