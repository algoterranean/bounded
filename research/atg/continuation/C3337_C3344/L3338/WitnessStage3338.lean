import StageSum3338
namespace ATG.PAResearch.L3338
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3277 ATG.PAResearch.L3293 ATG.PAResearch.L3321
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3261
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.ActualDecisionSyntax
open Arithmetic (feval)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "pw" => powRun A P

-- p is the numeric *expanded* output-program payload, not necessarily
-- the original native decision code. The actual source runner relation
-- still requires its two-work literal arithmetization.
def WitnessSource3338 (RunOutput:A.α→A.α→A.α→A.α→Prop):Prop:=
  ∃p d,∀F n,F≠A.zero→(M).length F=A.succ n→NumericSat A P F→
    ∃t w,leP A t (pw (A.add n (twoA A)) d)∧
      RunOutput p F t w∧Check A P rawCheckD (rawEnv A F w)

def WitnessRelease3338(O c:A.α)(RunOutput:A.α→A.α→A.α→A.α→Prop):Prop:=
  ∀p F n s t w,F≠A.zero→(M).length F=A.succ n→ltP A p s→leP A t s→
    RunOutput p F t w→Check A P rawCheckD (rawEnv A F w)→
    ∃q b T W,leP A T (pw (A.add s (A.add n (twoA A))) (A.succ c))∧
      Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M O W F) (firstRecord true)

-- One actual output witness replaces the old all-query child-roster
-- stage premise. This theorem does not claim the source or release
-- compiler; they are explicitly named hypotheses.
include P in
theorem witnessToPositive3338(O c:A.α)(RunOutput:A.α→A.α→A.α→A.α→Prop)
    (hSource:WitnessSource3338 A P RunOutput)
    (hRelease:WitnessRelease3338 A P O c RunOutput):PositiveFast3321 A P O:=by
  obtain ⟨p,d,hsource⟩:=hSource
  let h:=stageDegree3321 A p (oneA A) d
  let H:=A.succ (A.mul (A.succ h) (A.succ c))
  refine ⟨H,(succ_le_lt A C _ _).mpr (succ_pos A C _),?_⟩
  intro F hF hs
  obtain ⟨n,hn⟩:=nonzeroLength3277 A P F hF
  obtain ⟨t,w,ht,hr,hval⟩:=hsource F n hF hn hs
  let B:=A.add n (twoA A)
  let s:=pw B h
  obtain ⟨hp,_,hcap⟩:=stageAbsorb3321 A P n p (oneA A) d
  have hbase:leP A B (pw B (oneA A)):=by rw [power_one];exact le_refl A C _
  obtain ⟨q,b,T,W,hTime,hRec⟩:=hRelease p F n s t w hF hn hp (le_trans A C _ _ _ ht (hcap B hbase)) hr hval
  have hh:leP A (oneA A) h:=(succ_le_lt A C _ _).mpr (succ_pos A C _)
  have hb1:leP A (oneA A) B:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (add_ge_right A C _ _)
  have hpow:leP A T (pw B H):=le_trans A C _ _ _ hTime (le_trans A C _ _ _
    (stageOverhead3321 A P n h (A.succ c) hh)
    (powerExpMono3321 A P B (A.mul (A.succ h) (A.succ c)) H hb1 (lt_le A _ _ (lt_self_succ A C _))))
  exact clippedClock3261 A P q b n T (pw B H) O W F H true hRec ((powRun_graph A P _ _ _).mpr rfl) hpow

#print axioms witnessToPositive3338
end ATG.PAResearch.L3338
