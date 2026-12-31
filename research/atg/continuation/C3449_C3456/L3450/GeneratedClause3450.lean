import FlagWords3450
namespace ATG.PAResearch.L3450
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Unlike ClauseSchedule, this source condition contains NO input
-- flags or local flag recurrence, only raw literal token and numeric
-- paid beta boundary data, and admissible variable address.
structure ClauseRawSchedule3450(plan:ClausePlan3450 A)(n T F width:A.α):Prop where
  varBound:∀k,ltP A k plan.count→ltP A (var3450 A P plan k) width
  paid:∀k,ltP A k plan.count→leP A (nextRow3450 A P plan k) T
  rowNext:∀k,ltP A k plan.count→ row3450 A P plan (A.succ k)=nextRow3450 A P plan k
  ipNext:∀k,ltP A k plan.count→ ip3450 A P plan (A.succ k)=nextIp3450 A P plan k
  signRaw:∀k,ltP A k plan.count→RawToken3442 A P n F (ip3450 A P plan k) 1 2 (if pos3450 A P plan k then 1 else 2)
  firstRaw:∀k,ltP A k plan.count→RawToken3442 A P n F (next3_3442 A P (ip3450 A P plan k)) 2 1 1
  strokeRaw:∀k,ltP A k plan.count→RawStrokeRun3434 A P n (extraIp3450 A P plan k) F (var3450 A P plan k)
  endRaw:∀k,ltP A k plan.count→RawToken3442 A P n F (endIp3450 A P plan k) 2 1 2

-- Replace only untrusted flag placeholders, leaving source schedule
-- and all literal data exactly as before.
def setFlags3450(plan:ClausePlan3450 A)(Hf Cf:A.α):ClausePlan3450 A:=
  {plan with hitFlags:=Hf,capFlags:=Cf}

-- Complete every internal actual clause boundary and exact semantic
-- prefix truth/cap from source-only paid raw schedule. Flag words are
-- constructed inside PA by literal comprehension; later physical
-- boundary states/frames are proved by literal PA induction.
include P in
theorem generatedClauseAll3450(raw:List Bool)(q b:Nat)(inside:Bool→Bool→Nat)(initialCap:Bool)
    (plan:ClausePlan3450 A)(n T origin W F w width:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hMachine:ClauseMachine3450 raw q b inside)
    (hSchedule:ClauseRawSchedule3450 A P plan n T F width)
    (hWidth:leP A (sc M width) T)
    (hTape:WitnessTape3434 A P (num M q) (num M b) n T origin W w width)
    (hBase:EchoFrame3426 A P (num M q) (num M b) n T origin (row3450 A P plan A.zero)
      W (num M (inside false initialCap)) (ip3450 A P plan A.zero) A.zero):
    ∀k,leP A k plan.count→∃hit cap:Bool,
      (hit=true↔∃j,ltP A j k∧litTruth3450 A P plan w j)∧
      (cap=true↔initialCap=true∨∃j,ltP A j k∧A.succ (var3450 A P plan j)=width)∧
      EchoFrame3426 A P (num M q) (num M b) n T origin (row3450 A P plan k)
        W (num M (inside hit cap)) (ip3450 A P plan k) A.zero:=by
  obtain ⟨Hf,Cf,hH0,hC0,hHitStep,hCapStep,hHall,hCall⟩:=generatedFlags3450 A P plan w width initialCap
  let plan':=setFlags3450 A plan Hf Cf
  have hFullSchedule:ClauseSchedule3450 A P plan' n T F w width:=
    ⟨hSchedule.varBound,hSchedule.paid,hSchedule.rowNext,hSchedule.ipNext,hSchedule.signRaw,hSchedule.firstRaw,hSchedule.strokeRaw,hSchedule.endRaw,hHitStep,hCapStep⟩
  have hBase':ClauseBoundary3450 A P inside A.zero (num M q) (num M b) n T origin W plan'.rowA plan'.rowB plan'.ipA plan'.ipB plan'.hitFlags plan'.capFlags:=
    ⟨false,initialCap,by simpa [plan',setFlags3450] using hH0,hC0.symm,hBase⟩
  intro k hk
  obtain ⟨hit,cap,hHit,hCap,hFrame⟩:=clauseAll3450 A P raw q b inside plan' n T origin W F w width hTrace hMachine hFullSchedule hWidth hTape hBase' k hk
  exact ⟨hit,cap,hHit.trans (hHall k hk),hCap.trans (hCall k hk),hFrame⟩

#print axioms generatedClauseAll3450
end ATG.PAResearch.L3450
