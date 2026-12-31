import GeneratedClause3450
namespace ATG.PAResearch.L3450
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def ClauseCloseCert3450(raw:List Bool)(q b:Nat)(inside:Bool→Bool→Nat)(outside:Bool→Nat):Prop:=
  ∀hit cap:Bool, ∃s1 s2:Nat,inside hit cap<q∧s1<q∧s2<q∧outside cap≤q+1∧22≤q+1∧
    StdToken3442 raw q b (inside hit cap) s1 s2 (if hit then outside cap else 22)
      1 1 2 2 (if hit then 1 else 2) (if hit then 2 else 1)

-- From a source-only paid raw clause schedule, complete all internal
-- literal rows and actual closing token. If some represented literal
-- true then actual outside (cap) mode; otherwise rejected candidate
-- carry22. Candidate tape unchanged, exact closing input/head.
include P in
theorem completeClause3450(raw:List Bool)(q b:Nat)(inside:Bool→Bool→Nat)(outside:Bool→Nat)(initialCap:Bool)
    (plan:ClausePlan3450 A)(n T origin W F w width:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hMachine:ClauseMachine3450 raw q b inside)
    (hSchedule:ClauseRawSchedule3450 A P plan n T F width)
    (hClose:ClauseCloseCert3450 raw q b inside outside)
    (hWidth:leP A (sc M width) T)
    (hTape:WitnessTape3434 A P (num M q) (num M b) n T origin W w width)
    (hBase:EchoFrame3426 A P (num M q) (num M b) n T origin (row3450 A P plan A.zero)
      W (num M (inside false initialCap)) (ip3450 A P plan A.zero) A.zero)
    (hCloseTime:ltP A (sc M (sc M (row3450 A P plan plan.count))) T)
    (hCloseRaw:RawToken3442 A P n F (ip3450 A P plan plan.count) 1 1 2):
    ∃hit cap:Bool,
      (hit=true↔∃j,ltP A j plan.count∧litTruth3450 A P plan w j)∧
      (cap=true↔initialCap=true∨∃j,ltP A j plan.count∧A.succ (var3450 A P plan j)=width)∧
      EchoFrame3426 A P (num M q) (num M b) n T origin
        (next3_3442 A P (row3450 A P plan plan.count)) W (num M (if hit then outside cap else 22))
        (if hit then next3_3442 A P (ip3450 A P plan plan.count) else sc M (sc M (ip3450 A P plan plan.count)))
        (if hit then A.zero else (M).one):=by
  obtain ⟨hit,cap,hHit,hCap,hFrame⟩:=generatedClauseAll3450 A P raw q b inside initialCap plan n T origin W F w width
    hTrace hMachine hSchedule hWidth hTape hBase plan.count (le_refl A C _)
  obtain ⟨s1,s2,h0,h1,h2,hYes,hNo,hTable⟩:=hClose hit cap
  exact ⟨hit,cap,hHit,hCap,closingToken3442 A P raw q b (inside hit cap) s1 s2 (outside cap) 22 hit
    h0 h1 h2 hYes hNo n T origin (row3450 A P plan plan.count) (ip3450 A P plan plan.count) W F
    hTrace hCloseTime hCloseRaw hTape.1 hFrame hTable⟩
#print axioms completeClause3450
end ATG.PAResearch.L3450
