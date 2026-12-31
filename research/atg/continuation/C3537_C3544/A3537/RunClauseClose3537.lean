import OpenComplete3450
namespace ATG.PAResearch.A3537
open ATG.PAResearch.L3450
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

local notation "J" => num M 2

include P in
theorem closingToken3537(raw:List Bool)(q b s0 s1 s2 sYes sFail:Nat)(hit:Bool)
    (hs0:s0<q)(hs1:s1<q)(hs2:s2<q)(hsYes:sYes≤q+1)(hsFail:sFail≤q+1)
    (n T origin i ip W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A (sc M (sc M i)) T)(hRaw:RawToken3442 A P n F ip 1 1 2)
    (hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T origin J A.zero) (num M 2))
    (hFrame:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M s0) ip A.zero)
    (hTable:StdToken3442 raw q b s0 s1 s2 (if hit then sYes else sFail) 1 1 2 2 1 (if hit then 2 else 1)):
    EchoFrame3426 A P (num M q) (num M b) n T origin (sc M (sc M (sc M i))) W
      (num M (if hit then sYes else sFail)) (if hit then sc M (sc M (sc M ip)) else sc M (sc M ip))
      A.zero:=by
  obtain ⟨hp,h0,h1,h2⟩:=hRaw
  cases hit
  · exact tokenThree3442 A P raw q b s0 s1 s2 sFail 1 1 2 2 1 1 hs0 hs1 hs2 hsFail
      n T origin i ip (sc M (sc M ip)) A.zero A.zero W F hTrace hi (zero_le A C _) hp h0 h1 h2 hRead hFrame hTable
      (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)) (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩))
  · exact tokenThree3442 A P raw q b s0 s1 s2 sYes 1 1 2 2 1 2 hs0 hs1 hs2 hsYes
      n T origin i ip (sc M (sc M (sc M ip))) A.zero A.zero W F hTrace hi (zero_le A C _) hp h0 h1 h2 hRead hFrame hTable
      (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)) (inputRight3442 A P n _ hp)


def ClauseCloseCert3537(raw:List Bool)(q b:Nat)(inside:Bool→Bool→Nat)(outside:Bool→Nat):Prop:=
  ∀hit cap:Bool, ∃s1 s2:Nat,inside hit cap<q∧s1<q∧s2<q∧outside cap≤q+1∧228≤q+1∧
    StdToken3442 raw q b (inside hit cap) s1 s2 (if hit then outside cap else 228)
      1 1 2 2 1 (if hit then 2 else 1)

-- From a source-only paid raw clause schedule, complete all internal
-- literal rows and actual closing token. If some represented literal
-- true then actual outside (cap) mode; otherwise rejected candidate
-- carry228. Candidate tape unchanged, exact closing input/head.
include P in
theorem completeClause3537(raw:List Bool)(q b:Nat)(inside:Bool→Bool→Nat)(outside:Bool→Nat)(initialCap:Bool)
    (plan:ClausePlan3450 A)(n T origin W F w width:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hMachine:ClauseMachine3450 raw q b inside)
    (hSchedule:ClauseRawSchedule3450 A P plan n T F width)
    (hClose:ClauseCloseCert3537 raw q b inside outside)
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
        (next3_3442 A P (row3450 A P plan plan.count)) W (num M (if hit then outside cap else 228))
        (if hit then next3_3442 A P (ip3450 A P plan plan.count) else sc M (sc M (ip3450 A P plan plan.count)))
        A.zero:=by
  obtain ⟨hit,cap,hHit,hCap,hFrame⟩:=generatedClauseAll3450 A P raw q b inside initialCap plan n T origin W F w width
    hTrace hMachine hSchedule hWidth hTape hBase plan.count (le_refl A C _)
  obtain ⟨s1,s2,h0,h1,h2,hYes,hNo,hTable⟩:=hClose hit cap
  exact ⟨hit,cap,hHit,hCap,closingToken3537 A P raw q b (inside hit cap) s1 s2 (outside cap) 228 hit
    h0 h1 h2 hYes hNo n T origin (row3450 A P plan plan.count) (ip3450 A P plan plan.count) W F
    hTrace hCloseTime hCloseRaw hTape.1 hFrame hTable⟩

include P in
theorem openCompleteClause3537(raw:List Bool)(q b s0 s1 s2:Nat)(inside:Bool→Bool→Nat)(outside:Bool→Nat)(initialCap:Bool)
    (hs0:s0<q)(hs1:s1<q)(hs2:s2<q)(hs3:inside false initialCap≤q+1)
    (plan:ClausePlan3450 A)(n T origin i ip W F w width:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hMachine:ClauseMachine3450 raw q b inside)
    (hSchedule:ClauseRawSchedule3450 A P plan n T F width)
    (hClose:ClauseCloseCert3537 raw q b inside outside)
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
        (next3_3442 A P (row3450 A P plan plan.count)) W (num M (if hit then outside cap else 228))
        (if hit then next3_3442 A P (ip3450 A P plan plan.count) else sc M (sc M (ip3450 A P plan plan.count)))
        A.zero:=by
  have hEntry:=openingToken3442 A P raw q b s0 s1 s2 (inside false initialCap) hs0 hs1 hs2 hs3
    n T origin i ip W F hTrace hOpenTime hOpenRaw hTape.1 hBase hOpen
  have hStart:EchoFrame3426 A P (num M q) (num M b) n T origin (row3450 A P plan A.zero)
      W (num M (inside false initialCap)) (ip3450 A P plan A.zero) A.zero:=by
    rw [hFirstRow,hFirstIp];exact hEntry
  exact completeClause3537 A P raw q b inside outside initialCap plan n T origin W F w width
    hTrace hMachine hSchedule hClose hWidth hTape hStart hCloseTime hCloseRaw


#print axioms closingToken3537
#print axioms completeClause3537
#print axioms openCompleteClause3537
end ATG.PAResearch.A3537
