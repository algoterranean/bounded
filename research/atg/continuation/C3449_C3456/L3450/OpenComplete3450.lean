import CompleteClause3450
namespace ATG.PAResearch.L3450
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Full actual clause operation including opening token, all variable
-- literals of arbitrary internal count, and closing token. Raw token
-- data and paid beta schedule only; state sequence, cumulative flags,
-- and candidate preservation are derived.
include P in
theorem openCompleteClause3450(raw:List Bool)(q b s0 s1 s2:Nat)(inside:Bool→Bool→Nat)(outside:Bool→Nat)(initialCap:Bool)
    (hs0:s0<q)(hs1:s1<q)(hs2:s2<q)(hs3:inside false initialCap≤q+1)
    (plan:ClausePlan3450 A)(n T origin i ip W F w width:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hMachine:ClauseMachine3450 raw q b inside)
    (hSchedule:ClauseRawSchedule3450 A P plan n T F width)
    (hClose:ClauseCloseCert3450 raw q b inside outside)
    (hWidth:leP A (sc M width) T)
    (hTape:WitnessTape3434 A P (num M q) (num M b) n T origin W w width)
    (hBase:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M s0) ip A.zero)
    (hOpenTime:ltP A (sc M (sc M i)) T)(hOpenRaw:RawToken3442 A P n F ip 1 1 1)
    (hOpen:StdToken3442 raw q b s0 s1 s2 (inside false initialCap) 1 1 1 2 1 2)
    (hFirstRow:row3450 A P plan A.zero=next3_3442 A P i)
    (hFirstIp:ip3450 A P plan A.zero=next3_3442 A P ip)
    (hCloseTime:ltP A (sc M (sc M (row3450 A P plan plan.count))) T)
    (hCloseRaw:RawToken3442 A P n F (ip3450 A P plan plan.count) 1 1 2):
    ∃hit cap:Bool,
      (hit=true↔∃j,ltP A j plan.count∧litTruth3450 A P plan w j)∧
      (cap=true↔initialCap=true∨∃j,ltP A j plan.count∧A.succ (var3450 A P plan j)=width)∧
      EchoFrame3426 A P (num M q) (num M b) n T origin
        (next3_3442 A P (row3450 A P plan plan.count)) W (num M (if hit then outside cap else 22))
        (if hit then next3_3442 A P (ip3450 A P plan plan.count) else sc M (sc M (ip3450 A P plan plan.count)))
        (if hit then A.zero else (M).one):=by
  have hEntry:=openingToken3442 A P raw q b s0 s1 s2 (inside false initialCap) hs0 hs1 hs2 hs3
    n T origin i ip W F hTrace hOpenTime hOpenRaw hTape.1 hBase hOpen
  have hStart:EchoFrame3426 A P (num M q) (num M b) n T origin (row3450 A P plan A.zero)
      W (num M (inside false initialCap)) (ip3450 A P plan A.zero) A.zero:=by
    rw [hFirstRow,hFirstIp];exact hEntry
  exact completeClause3450 A P raw q b inside outside initialCap plan n T origin W F w width
    hTrace hMachine hSchedule hClose hWidth hTape hStart hCloseTime hCloseRaw

#print axioms openCompleteClause3450
end ATG.PAResearch.L3450
