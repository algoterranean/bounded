import ReservedPhysical3301
namespace ATG.PAResearch.L3305
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3277 ATG.PAResearch.L3293 ATG.PAResearch.L3301
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode PaperI.TerminalFormula PaperI.ActualDecisionSyntax
set_option maxHeartbeats 4000000
set_option linter.unnecessarySeqFocus false
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord
def ReservedReceipt3305(v:Bool)(F n t Z:A.α):Prop :=
  Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M codeW Z F) (firstRecord v)

include P in
theorem receiptClock3305(v:Bool)(F n t Z:A.α)(h:ReservedReceipt3305 A P v F n t Z):
    ∃d,leP A (oneA A) d∧NumericTerminal A P v codeW F d:=by
  apply unclockedToClocked2933 A P
  refine ⟨t,q,b,n,Z,?_⟩
  apply (formula_local _ (firstRecord_scoped v) _ _).mpr h
  all_goals intro j hj <;> interval_cases j <;> rfl

include P in
theorem receiptRejectSound3305(F n t Z:A.α)(hf:legal2933 A P F)
    (h:ReservedReceipt3305 A P false F n t Z):¬NumericSat A P F:=by
  intro hs
  obtain ⟨d,_,ht⟩:=receiptClock3305 A P false F n t Z h
  exact reservedLegalSound3301 A P F hf d (Or.inr ⟨ht,hs⟩)

include P in
theorem receiptRejectComplete3305(F:A.α)(hf:legal2933 A P F)(hs:¬NumericSat A P F):
    ∃n t Z,ReservedReceipt3305 A P false F n t Z:=by
  obtain ⟨n,p,t,Z,_,_,_,h⟩:=exhaustiveRejectLower3301 A P F hf hs
  exact ⟨n,t,Z,h⟩

include P in
theorem receiptExactSize3305(v:Bool)(F n t Z:A.α)(h:ReservedReceipt3305 A P v F n t Z):
    (M).length Z=A.succ (A.add (rankSize2965 A P q b) (A.mul (A.succ t) (width2965 A P q n t))):=by
  have hv:Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M codeW Z F) (validNativeTraceFormula .decision):=
    ((firstRecordExact3229 A P q b n t codeW Z F v).mp h).1
  exact ((bodyExact3229 A P q b n t codeW Z F).mp hv.2).2.2.1

include P in
theorem receiptElapsedPaid3305(v:Bool)(F n t Z:A.α)(h:ReservedReceipt3305 A P v F n t Z):
    leP A t ((M).length Z):=by
  have hw2:leP A (oneA A) (num M 10):=by
    have h1:=numMono2965 A P 1 10 (by decide)
    change leP A (A.add A.zero (oneA A)) (num M 10) at h1
    rw [zero_add A C] at h1
    exact h1
  have hw:leP A (oneA A) (width2965 A P q n t):=by
    rw [widthExact2965 A P]
    have hu:=mul_mono_left A C _ _ (A.succ t) hw2
    rw [oneA,mul_one A C,mul_comm A C (A.succ t) (num M 10)] at hu
    exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr (succ_pos A C t)) (le_trans A C _ _ _ hu (add_ge_right A C _ _))
  rw [receiptExactSize3305 A P v F n t Z h]
  have hh:=mul_mono_left A C _ _ (A.succ t) hw
  rw [oneA,mul_one A C] at hh
  exact le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C t)) (le_trans A C _ _ _ hh (le_trans A C _ _ _ (add_ge_right A C _ _) (lt_le A _ _ (lt_self_succ A C _))))
#print axioms receiptClock3305
#print axioms receiptRejectSound3305
#print axioms receiptRejectComplete3305
#print axioms receiptExactSize3305
#print axioms receiptElapsedPaid3305
end ATG.PAResearch.L3305
