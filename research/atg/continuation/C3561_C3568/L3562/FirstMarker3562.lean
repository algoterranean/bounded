import Recovered3554
namespace ATG.PAResearch.L3450
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442
open ATG.PAResearch.L3546 ATG.PAResearch.L3554 ATG.PAResearch.L3514
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
-- Exact finite local certificate only. No intermediate actual state or semantic result is asserted.
def CoveredClauseMachine3554(raw:List Bool)(q b:Nat)(inside:Bool→Bool→Nat)(states:List Nat):Prop:=
  ∀hit cap pos:Bool,∃sign1 sign2 first f1 f2 stroke s1 s2:Nat,
    ∃capS:Bool→Nat,∃rew:Bool→Bool→Nat,
    let sg:=if pos then 1 else 0
    StdSignPrelude3442 raw q b (inside hit cap) sign1 sign2 first f1 f2 stroke sg∧
    LiteralEndCert3434 raw q b stroke s1 s2 sg hit cap capS rew inside∧
    StdStrokeRepeat3434 raw q b stroke s1 s2∧
    ∀s∈[inside hit cap,sign1,sign2,first,f1,f2,stroke,s1,s2,capS false,capS true,
         rew false false,rew false true,rew true false,rew true true],s∈states
theorem coveredMachineBase3554(raw:List Bool)(q b:Nat)(inside:Bool→Bool→Nat)(states:List Nat)
  (h:CoveredClauseMachine3554 raw q b inside states):ClauseMachine3450 raw q b inside:=by
  intro hit cap pos
  obtain ⟨s1,s2,f,f1,f2,st,t1,t2,ca,r,hP,hL,hS,_⟩:=h hit cap pos
  exact ⟨s1,s2,f,f1,f2,st,t1,t2,ca,r,hP,hL,hS⟩
include P in
theorem clauseScheduledCoverage3554(raw:List Bool)(q b:Nat)(inside:Bool→Bool→Nat)(initialCap:Bool)(states:List Nat)
    (plan:ClausePlan3450 A)(n T origin W F w width t:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hMachine:CoveredClauseMachine3554 raw q b inside states)
    (hSchedule:ClauseRawSchedule3450 A P plan n T F width)
    (hWidth:leP A (sc M width) T)
    (hTape:WitnessTape3434 A P (num M q) (num M b) n T origin W w width)
    (hBase:EchoFrame3426 A P (num M q) (num M b) n T origin (row3450 A P plan A.zero)
      W (num M (inside false initialCap)) (ip3450 A P plan A.zero) A.zero)
    (hLo:leP A (row3450 A P plan A.zero) t)(hHi:ltP A t (row3450 A P plan plan.count)):
    StateIn3514 A P (num M q) (num M b) n T t W states:=by
  obtain ⟨k,hk,hklo,hkhi⟩:=crossPaidBoundary3546 A P plan.rowA plan.rowB t plan.count hLo hHi
  change leP A (row3450 A P plan k) t at hklo
  change ltP A t (row3450 A P plan (A.succ k)) at hkhi
  obtain ⟨hit,cap,_,_,hFrame⟩:=generatedClauseAll3450 A P raw q b inside initialCap plan n T origin W F w width
    hTrace (coveredMachineBase3554 raw q b inside states hMachine) hSchedule hWidth hTape hBase k (lt_le A _ _ hk)
  let pos:=pos3450 A P plan k
  let sg:=if pos then 1 else 0
  obtain ⟨sign1,sign2,first,f1,f2,stroke,s1,s2,capS,rew,hPrelude,hLiteral,hStroke,hStates⟩:=hMachine hit cap pos
  have hsg:sg≤1:=by unfold sg;split <;> decide
  have hSign:RawToken3442 A P n F (ip3450 A P plan k) 1 2 (if sg=1 then 1 else 2):=by
    have hsign:=hSchedule.signRaw k hk
    cases hp:pos3450 A P plan k <;> simp [sg,pos,hp] at hsign ⊢ <;> exact hsign
  have hEnd:ltP A (A.add (sc M (next3_3442 A P (endRow3450 A P plan k))) (A.succ (var3450 A P plan k))) T:=by
    have hpay:=hSchedule.paid k hk
    unfold nextRow3450 at hpay
    rw [scEq3005 A P] at hpay
    exact (succ_le_lt A C _ _).mp hpay
  obtain ⟨newHit,newCap,_,_,hCover,_⟩:=clauseLiteralCovered3554 A P raw q b (inside hit cap) sign1 sign2 first f1 f2 stroke s1 s2 sg hit cap capS rew inside
    n T origin (row3450 A P plan k) (ip3450 A P plan k) W F w width (var3450 A P plan k) hTrace hPrelude hLiteral hsg hStroke
    (hSchedule.varBound k hk) hWidth hSign (hSchedule.firstRaw k hk) (hSchedule.strokeRaw k hk) (hSchedule.endRaw k hk) hTape hFrame hEnd
  rw [hSchedule.rowNext k hk] at hkhi
  have hSt:=hCover t hklo hkhi
  obtain ⟨u,hu,hBit⟩:=hSt
  refine ⟨u,hStates u ?_,hBit⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases newHit <;> simp
#print axioms coveredMachineBase3554
#print axioms clauseScheduledCoverage3554
end ATG.PAResearch.L3450

namespace ATG.PAResearch.L3450
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3554 ATG.PAResearch.L3514
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2
def ClauseCloseCovered3554(raw:List Bool)(q b:Nat)(inside:Bool→Bool→Nat)(outside:Bool→Nat)(states:List Nat):Prop:=
  ∀hit cap:Bool, ∃s1 s2:Nat,inside hit cap<q∧s1<q∧s2<q∧outside cap≤q+1∧22≤q+1∧
    StdToken3442 raw q b (inside hit cap) s1 s2 (if hit then outside cap else 22)
      1 1 2 2 (if hit then 1 else 2) (if hit then 2 else 1)∧
    inside hit cap∈states∧s1∈states∧s2∈states
include P in
theorem closingCovered3554(raw:List Bool)(q b s0 s1 s2 sYes sFail:Nat)(hit:Bool)
    (hs0:s0<q)(hs1:s1<q)(hs2:s2<q)(hsYes:sYes≤q+1)(hsFail:sFail≤q+1)
    (n T origin i ip W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A (sc M (sc M i)) T)(hRaw:RawToken3442 A P n F ip 1 1 2)
    (hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T origin J A.zero) (num M 2))
    (hFrame:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M s0) ip A.zero)
    (hTable:StdToken3442 raw q b s0 s1 s2 (if hit then sYes else sFail) 1 1 2 2 (if hit then 1 else 2) (if hit then 2 else 1)):
    (∀j,leP A i j→ltP A j (sc M (sc M (sc M i)))→StateIn3514 A P (num M q) (num M b) n T j W [s0,s1,s2])∧
    EchoFrame3426 A P (num M q) (num M b) n T origin (sc M (sc M (sc M i))) W
      (num M (if hit then sYes else sFail)) (if hit then sc M (sc M (sc M ip)) else sc M (sc M ip))
      (if hit then A.zero else (M).one):=by
  obtain ⟨hp,h0,h1,h2⟩:=hRaw
  cases hit
  · have out:=tokenThreeCovered3546 A P raw q b s0 s1 s2 sFail 1 1 2 2 2 1 hs0 hs1 hs2 hsFail
      n T origin i ip (sc M (sc M ip)) A.zero (M).one W F hTrace hi (zero_le A C _) hp h0 h1 h2 hRead hFrame hTable
      (Or.inr (Or.inr ⟨rfl,(zero_add A C _).symm⟩)) (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩))
    refine ⟨?_,out.2.2.2⟩
    intro j hlo hhi
    rcases threePositions3554 A P i j hlo hhi with he|he|he
    · exact ⟨s0,by simp,he.symm ▸ out.1⟩
    · exact ⟨s1,by simp,he.symm ▸ out.2.1⟩
    · exact ⟨s2,by simp,he.symm ▸ out.2.2.1⟩
  · have out:=tokenThreeCovered3546 A P raw q b s0 s1 s2 sYes 1 1 2 2 1 2 hs0 hs1 hs2 hsYes
      n T origin i ip (sc M (sc M (sc M ip))) A.zero A.zero W F hTrace hi (zero_le A C _) hp h0 h1 h2 hRead hFrame hTable
      (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)) (inputRight3442 A P n _ hp)
    refine ⟨?_,out.2.2.2⟩
    intro j hlo hhi
    rcases threePositions3554 A P i j hlo hhi with he|he|he
    · exact ⟨s0,by simp,he.symm ▸ out.1⟩
    · exact ⟨s1,by simp,he.symm ▸ out.2.1⟩
    · exact ⟨s2,by simp,he.symm ▸ out.2.2.1⟩
#print axioms closingCovered3554
end ATG.PAResearch.L3450


namespace ATG.PAResearch.L3450
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442
open ATG.PAResearch.L3514 ATG.PAResearch.L3554
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem completeClauseCovered3554(raw:List Bool)(q b:Nat)(inside:Bool→Bool→Nat)(outside:Bool→Nat)(initialCap:Bool)(states:List Nat)
    (plan:ClausePlan3450 A)(n T origin W F w width:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hMachine:CoveredClauseMachine3554 raw q b inside states)
    (hSchedule:ClauseRawSchedule3450 A P plan n T F width)
    (hClose:ClauseCloseCovered3554 raw q b inside outside states)
    (hWidth:leP A (sc M width) T)
    (hTape:WitnessTape3434 A P (num M q) (num M b) n T origin W w width)
    (hBase:EchoFrame3426 A P (num M q) (num M b) n T origin (row3450 A P plan A.zero)
      W (num M (inside false initialCap)) (ip3450 A P plan A.zero) A.zero)
    (hCloseTime:ltP A (sc M (sc M (row3450 A P plan plan.count))) T)
    (hCloseRaw:RawToken3442 A P n F (ip3450 A P plan plan.count) 1 1 2):
    ∃hit cap:Bool,
      (hit=true↔∃j,ltP A j plan.count∧litTruth3450 A P plan w j)∧
      (cap=true↔initialCap=true∨∃j,ltP A j plan.count∧A.succ (var3450 A P plan j)=width)∧
      (∀t,leP A (row3450 A P plan A.zero) t→ltP A t (next3_3442 A P (row3450 A P plan plan.count))→
       StateIn3514 A P (num M q) (num M b) n T t W states)∧
      EchoFrame3426 A P (num M q) (num M b) n T origin
        (next3_3442 A P (row3450 A P plan plan.count)) W (num M (if hit then outside cap else 22))
        (if hit then next3_3442 A P (ip3450 A P plan plan.count) else sc M (sc M (ip3450 A P plan plan.count)))
        (if hit then A.zero else (M).one):=by
  obtain ⟨hit,cap,hHit,hCap,hFrame⟩:=generatedClauseAll3450 A P raw q b inside initialCap plan n T origin W F w width
    hTrace (coveredMachineBase3554 raw q b inside states hMachine) hSchedule hWidth hTape hBase plan.count (le_refl A C _)
  obtain ⟨s1,s2,h0,h1,h2,hYes,hNo,hTable,hc0,hc1,hc2⟩:=hClose hit cap
  obtain ⟨hCover,hFinal⟩:=closingCovered3554 A P raw q b (inside hit cap) s1 s2 (outside cap) 22 hit
    h0 h1 h2 hYes hNo n T origin (row3450 A P plan plan.count) (ip3450 A P plan plan.count) W F
    hTrace hCloseTime hCloseRaw hTape.1 hFrame hTable
  refine ⟨hit,cap,hHit,hCap,?_,hFinal⟩
  intro t hlo hhi
  by_cases hearly:ltP A t (row3450 A P plan plan.count)
  · exact clauseScheduledCoverage3554 A P raw q b inside initialCap states plan n T origin W F w width t
      hTrace hMachine hSchedule hWidth hTape hBase hlo hearly
  · obtain ⟨u,hu,hBit⟩:=hCover t (not_lt_le A C _ _ hearly) hhi
    refine ⟨u,?_,hBit⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact hc0
    · exact hc1
    · exact hc2
#print axioms completeClauseCovered3554
end ATG.PAResearch.L3450


namespace ATG.PAResearch.L3450
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442
open ATG.PAResearch.L3514 ATG.PAResearch.L3554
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
theorem openCompleteCovered3554(raw:List Bool)(q b s0 s1 s2:Nat)(inside:Bool→Bool→Nat)(outside:Bool→Nat)(initialCap:Bool)(states:List Nat)
    (hs0:s0<q)(hs1:s1<q)(hs2:s2<q)(hs3:inside false initialCap≤q+1)
    (plan:ClausePlan3450 A)(n T origin i ip W F w width:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hMachine:CoveredClauseMachine3554 raw q b inside states)
    (hSchedule:ClauseRawSchedule3450 A P plan n T F width)
    (hClose:ClauseCloseCovered3554 raw q b inside outside states)
    (hWidth:leP A (sc M width) T)
    (hTape:WitnessTape3434 A P (num M q) (num M b) n T origin W w width)
    (hBase:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M s0) ip A.zero)
    (hOpenTime:ltP A (sc M (sc M i)) T)(hOpenRaw:RawToken3442 A P n F ip 1 1 1)
    (hOpen:StdToken3442 raw q b s0 s1 s2 (inside false initialCap) 1 1 1 2 1 2)
    (hOpenStates:s0∈states∧s1∈states∧s2∈states)
    (hFirstRow:row3450 A P plan A.zero=next3_3442 A P i)
    (hFirstIp:ip3450 A P plan A.zero=next3_3442 A P ip)
    (hCloseTime:ltP A (sc M (sc M (row3450 A P plan plan.count))) T)
    (hCloseRaw:RawToken3442 A P n F (ip3450 A P plan plan.count) 1 1 2):
    ∃hit cap:Bool,
      (hit=true↔∃j,ltP A j plan.count∧litTruth3450 A P plan w j)∧
      (cap=true↔initialCap=true∨∃j,ltP A j plan.count∧A.succ (var3450 A P plan j)=width)∧
      (∀t,leP A i t→ltP A t (next3_3442 A P (row3450 A P plan plan.count))→
       StateIn3514 A P (num M q) (num M b) n T t W states)∧
      EchoFrame3426 A P (num M q) (num M b) n T origin
        (next3_3442 A P (row3450 A P plan plan.count)) W (num M (if hit then outside cap else 22))
        (if hit then next3_3442 A P (ip3450 A P plan plan.count) else sc M (sc M (ip3450 A P plan plan.count)))
        (if hit then A.zero else (M).one):=by
  obtain ⟨hp,h0,h1,h2⟩:=hOpenRaw
  have hEntry:=tokenThreeCovered3546 A P raw q b s0 s1 s2 (inside false initialCap) 1 1 1 2 1 2 hs0 hs1 hs2 hs3
    n T origin i ip (sc M (sc M (sc M ip))) A.zero A.zero W F hTrace hOpenTime (zero_le A C _) hp h0 h1 h2 hTape.1 hBase hOpen
    (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)) (inputRight3442 A P n _ hp)
  have hStart:EchoFrame3426 A P (num M q) (num M b) n T origin (row3450 A P plan A.zero)
      W (num M (inside false initialCap)) (ip3450 A P plan A.zero) A.zero:=by
    rw [hFirstRow,hFirstIp];exact hEntry.2.2.2
  obtain ⟨hit,cap,hHit,hCap,hCover,hFinal⟩:=completeClauseCovered3554 A P raw q b inside outside initialCap states plan n T origin W F w width
    hTrace hMachine hSchedule hClose hWidth hTape hStart hCloseTime hCloseRaw

  refine ⟨hit,cap,hHit,hCap,?_,hFinal⟩
  intro t hlo hhi
  by_cases hearly:ltP A t (next3_3442 A P i)
  · rcases threePositions3554 A P i t hlo hearly with he|he|he
    · exact ⟨s0,hOpenStates.1,he.symm ▸ hEntry.1⟩
    · exact ⟨s1,hOpenStates.2.1,he.symm ▸ hEntry.2.1⟩
    · exact ⟨s2,hOpenStates.2.2,he.symm ▸ hEntry.2.2.1⟩
  · exact hCover t (hFirstRow.symm ▸ not_lt_le A C _ _ hearly) hhi
#print axioms openCompleteCovered3554
end ATG.PAResearch.L3450



namespace ATG.PAResearch.L3474
open ATG.PAResearch.L3458 ATG.PAResearch.L3466
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450
open ATG.PAResearch.L3514 ATG.PAResearch.L3554
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M

include P in
theorem actualClauseCovered3554(raw:List Bool)(q b s0 s1 s2:Nat)(inside:Bool→Bool→Nat)(outside:Bool→Nat)(initialCap:Bool)(states:List Nat)
    (hs0:s0<q)(hs1:s1<q)(hs2:s2<q)(hs3:inside false initialCap≤q+1)
    (F m start L w width T origin i W:A.α)
    (hNameBound:∀j a p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) j a p→ltP A a width)
    (hGrammar:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) start L))
    (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
    (hMachine:CoveredClauseMachine3554 raw q b inside states)(hClose:ClauseCloseCovered3554 raw q b inside outside states)
    (hWidth:leP A (sc M width) T)
    (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
    (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N s0) (tokenIp3458 A P start) A.zero)
    (hOpen:StdToken3442 raw q b s0 s1 s2 (inside false initialCap) 1 1 1 2 1 2)
    (hOpenStates:s0∈states∧s1∈states∧s2∈states)
    (hBudget:leP A (next3_3442 A P (A.add (next3_3442 A P i) (A.mul (N 4) L))) T):
    ∃r ip:A.α,∃hit cap:Bool,
      (hit=true↔RawHitI M (RawWindowCode M (GlobalRawCode M F m) start L) (fun j=>(M).bit j w))∧
      (cap=true↔initialCap=true∨∃j a p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) j a p∧A.succ a=width)∧
      leP A i r∧leP A r (A.add i (A.add (A.mul (N 4) L) (N 6)))∧
      (hit=true→ip=tokenIp3458 A P (A.add start L))∧
      (∀t,leP A i t→ltP A t r→StateIn3514 A P (N q) (N b) (A.mul (N 3) m) T t W states)∧
      EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N (if hit then outside cap else 22)) ip (if hit then A.zero else (M).one):=by
  obtain ⟨g,hRoster⟩:=rosterExists3466 A P F m start L width hGrammar hNameBound
  let startRow:=next3_3442 A P i
  let T0:=A.add startRow (A.mul (N 4) L)
  let n:=A.mul (N 3) m
  have hT0:leP A T0 T:=le_trans A C _ _ _ (next3Le3442 A P _) hBudget
  have hStart:leP A startRow T0:=add_ge_left A _ _
  obtain ⟨plan,hCount,hr0,hip0,hNames,hPol,hRows,hIps,hRaw,hCloseRaw⟩:=affineSchedule3474 A P g F m start L width startRow T0 hRoster (le_refl A C _)
  have hLast:leP A (row3450 A P plan plan.count) T0:=lastRowBudget3458 A P plan n T0 F width hRaw (hr0 ▸ hStart)
  have hPay3:leP A (next3_3442 A P (row3450 A P plan plan.count)) T:=by
    apply le_trans A C _ _ _ _ hBudget
    rw [next3Add3458 A P,next3Add3458 A P,add_comm A C (row3450 A P plan plan.count) (N 3),add_comm A C T0 (N 3)]
    exact add_mono_left A C _ _ _ hLast
  have hCloseTime:ltP A (sc M (sc M (row3450 A P plan plan.count))) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P _) hPay3
  have hOpenTime:ltP A (sc M (sc M i)) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P _) (le_trans A C _ _ _ hStart hT0)
  obtain ⟨ep,hEnd,hOpenCode,_,_⟩:=hGrammar.2
  have hCode:GlobalRawCode M F m start (nv M 0):=by
    have hx:=hOpenCode.2
    change GlobalRawCode M F m (A.add start A.zero) _ at hx
    rw [(C).add0] at hx;exact hx
  have hOpenRaw:=rawToken3458 A P F m start 0 hCode
  have hFirstIp:ip3450 A P plan A.zero=next3_3442 A P (tokenIp3458 A P start):=hip0.trans (tokenIpNext3458 A P start)
  obtain ⟨hit,cap,hH,hC,hCover,hFrame⟩:=openCompleteCovered3554 A P raw q b s0 s1 s2 inside outside initialCap states hs0 hs1 hs2 hs3 plan
    n T origin i (tokenIp3458 A P start) W F w width hTrace hMachine (rawScheduleBudget3458 A P plan n T0 T F width hRaw hT0)
    hClose hWidth hTape hBase hOpenTime hOpenRaw hOpen hOpenStates hr0 hFirstIp hCloseTime hCloseRaw
  let r:=next3_3442 A P (row3450 A P plan plan.count)
  let ip:=if hit then next3_3442 A P (ip3450 A P plan plan.count) else sc M (sc M (ip3450 A P plan plan.count))
  have hPC:(∃j,ltP A j plan.count∧litTruth3450 A P plan w j)↔RosterHit3466 A P g w g.count:=by
    rw [hCount];unfold RosterHit3466
    apply exists_congr;intro j
    constructor
    · rintro ⟨hj,hv⟩;exact ⟨hj,(planRosterTruth3466 A P g plan w j (hNames j hj) (hPol j hj)).mp hv⟩
    · rintro ⟨hj,hv⟩;exact ⟨hj,(planRosterTruth3466 A P g plan w j (hNames j hj) (hPol j hj)).mpr hv⟩
  have hCC:(∃j,ltP A j plan.count∧A.succ (var3450 A P plan j)=width)↔
      (∃j,ltP A j g.count∧A.succ (name3458 A P g j)=width):=by
    rw [hCount]
    apply exists_congr;intro j
    constructor
    · rintro ⟨hj,h⟩;exact ⟨hj,hNames j hj ▸ h⟩
    · rintro ⟨hj,h⟩;exact ⟨hj,(hNames j hj).symm ▸ h⟩
  refine ⟨r,ip,hit,cap,hH.trans (hPC.trans (rosterRawHit3466 A P g w F m start L width hRoster hGrammar).symm),
    hC.trans (or_congr Iff.rfl (hCC.trans (rosterCap3464 A P g F m start L width hRoster hGrammar))),?_,?_,?_,hCover,hFrame⟩
  · unfold r
    apply le_trans A C _ _ _ (next3Le3442 A P i)
    apply le_trans A C _ _ _ _ (next3Le3442 A P _)
    rw [hRows _ (by rw [hCount];exact le_refl A C _)]
    exact add_ge_left A _ _
  · have hr:leP A r (next3_3442 A P T0):=by
      unfold r
      rw [next3Add3458 A P,next3Add3458 A P,add_comm A C (row3450 A P plan plan.count) (N 3),add_comm A C T0 (N 3)]
      exact add_mono_left A C _ _ _ hLast
    have hEq:next3_3442 A P T0=A.add i (A.add (A.mul (N 4) L) (N 6)):=by
      unfold T0 startRow
      rw [next3Add3458 A P,next3Add3458 A P]
      letI : Std.Associative A.add := ⟨add_assoc A C⟩
      letI : Std.Commutative A.add := ⟨add_comm A C⟩
      calc
        _ = A.add i (A.add (A.mul (N 4) L) (A.add (N 3) (N 3))):=by ac_rfl
        _ = _ :=by rw [←numAdd2973 A P]
    exact hEq ▸ hr
  · intro hh
    simp only [ip,hh,if_true]
    rw [hIps _ (by rw [hCount];exact le_refl A C _),hCount]
    have hEndCursor:=closeUnique3466 A P F m start L _ ep hGrammar hEnd hRoster.close
    rw [hEndCursor,←tokenIpNext3458 A P,←(C).addS,←show suc M ep=A.succ ep from scEq3005 A P ep]
    rw [hEnd]
#print axioms actualClauseCovered3554
end ATG.PAResearch.L3474



namespace ATG.PAResearch.L3474
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3370 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3426 ATG.PAResearch.L3450
open ATG.PAResearch.L3514
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

def outerRangeD3554(states:List Nat):DFormula:=.all (.imp
  (dand (dle (.var 13) (.var 0)) (dlt (.var 0) (.var 1)))
  (stateSetD3514 states (.var 12) (.var 7) (.var 8) (.var 9) (.var 10) (.var 0)))
theorem outerRangeExact3554(states:List Nat)(r d k count a b q bits n T origin W i width F m:A.α):
 feval E (Arithmetic.push r (Arithmetic.push d (Arithmetic.push k (outerExecEnv3474 A count a b q bits n T origin W i width F m)))) (outerRangeD3554 states)↔
 (∀t,leP A i t→ltP A t r→StateIn3514 A P q bits n T t W states):=by
 unfold outerRangeD3554
 change (∀t,feval E (Arithmetic.push t (Arithmetic.push r (Arithmetic.push d (Arithmetic.push k (outerExecEnv3474 A count a b q bits n T origin W i width F m))))) (dand _ _)→feval E _ (stateSetD3514 _ _ _ _ _ _ _))↔_
 apply forall_congr';intro t
 rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dlt_eval E H,stateSetExact3514 A P]
 exact ⟨fun h hi ht=>h ⟨hi,ht⟩,fun h hp=>h hp.1 hp.2⟩
def outerCoveredD3554(outside:Bool→Bool→Nat)(states:List Nat):DFormula:=.imp (dle (.var 0) (.var 1))
 (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
   (.ex (dand (dle (.var 12) (.var 0)) (dand (dle (.var 0) (.add (.var 12) (.mul (nTerm3101 10) (.var 1))))
     (dand (outerRangeD3554 states) (boolCases3450 (fun seen=>boolCases3450 (fun cap=>outerFrameFlags3474 outside seen cap)))))))))

def OuterCoveredFrame3554(outside:Bool→Bool→Nat)(states:List Nat)(k d q bits n T origin W i width F m:A.α):Prop:=
 ∃r:A.α,leP A i r∧leP A r (A.add i (A.mul (N 10) d))∧
 (∀t,leP A i t→ltP A t r→StateIn3514 A P q bits n T t W states)∧
 ∃seen cap:Bool,(seen=true↔k≠A.zero)∧(cap=true↔CapPrefix3474 A P F m d width)∧
   EchoFrame3426 A P q bits n T origin r W (N (outside seen cap)) (tokenIp3458 A P d) A.zero

theorem outerCoveredExact3554(outside:Bool→Bool→Nat)(states:List Nat)(k count a b q bits n T origin W i width F m:A.α):
 feval E (Arithmetic.push k (outerExecEnv3474 A count a b q bits n T origin W i width F m)) (outerCoveredD3554 outside states)↔
 (leP A k count→OuterCoveredFrame3554 A P outside states k (beta E a b k) q bits n T origin W i width F m):=by
 unfold outerCoveredD3554
 change (feval E _ (dle _ _)→∃d,feval E (Arithmetic.push d (Arithmetic.push k (outerExecEnv3474 A count a b q bits n T origin W i width F m))) (dand _ _))↔_
 rw [Arithmetic.dle_eval E H];apply imp_congr Iff.rfl
 unfold OuterCoveredFrame3554
 constructor
 · rintro ⟨d,hd⟩
   rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H] at hd
   change d=beta E a b k∧(∃r,feval E _ (dand _ _)) at hd
   obtain ⟨rfl,r,hr⟩:=hd
   rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H] at hr
   obtain ⟨hlo,hr⟩:=hr
   rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H] at hr
   obtain ⟨hle,hh⟩:=hr
   rw [Arithmetic.dand_eval,outerRangeExact3554 A P] at hh
   obtain ⟨hcover,hh⟩:=hh
   rw [boolCasesExact3450 A P] at hh
   obtain ⟨seen,hs⟩:=hh
   rw [boolCasesExact3450 A P] at hs
   obtain ⟨cap,hcap⟩:=hs
   exact ⟨r,hlo,by simpa only [Arithmetic.teval,nTermEval3101 A P] using hle,hcover,seen,cap,(outerFlagsExact3474 A P outside seen cap r _ k count a b q bits n T origin W i width F m).mp hcap⟩
 · rintro ⟨r,hlo,hle,hcover,seen,cap,h⟩
   refine ⟨beta E a b k,?_⟩
   rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H]
   refine ⟨rfl,r,?_⟩
   rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H]
   refine ⟨hlo,?_⟩
   rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H]
   refine ⟨by simpa only [Arithmetic.teval,nTermEval3101 A P] using hle,?_⟩
   rw [Arithmetic.dand_eval,outerRangeExact3554 A P,boolCasesExact3450 A P]
   refine ⟨hcover,seen,?_⟩
   rw [boolCasesExact3450 A P]
   exact ⟨cap,(outerFlagsExact3474 A P outside seen cap r _ k count a b q bits n T origin W i width F m).mpr h⟩

#print axioms outerRangeExact3554
#print axioms outerCoveredExact3554
end ATG.PAResearch.L3474


namespace ATG.PAResearch.L3490
open ATG.PAResearch.L3474
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466
open ATG.PAResearch.L3514
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

include P in
theorem outerPrefixCovered3554(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)(states:List Nat)
 (F m w width T origin i W:A.α)
 (count a z K:A.α)
 (h0:beta E a z A.zero=A.zero)
 (hedges:∀j,ltP A j count→∃L,ActualClause3474 A P F m (beta E a z j) L∧beta E a z (A.succ j)=A.add (beta E a z j) L)
 (hK:leP A K count)
 (hNames:∀j L,ltP A j K→ActualClause3474 A P F m (beta E a z j) L→
    ∀j' a' p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) (beta E a z j) L) j' a' p→ltP A a' width)
 (hHit:∀j L,ltP A j K→ActualClause3474 A P F m (beta E a z j) L→
    RawHitI M (RawWindowCode M (GlobalRawCode M F m) (beta E a z j) L) (fun j=>(M).bit j w))
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)
 (hInner:CoveredClauseMachine3554 raw q b inside states)
 (hClose:ClauseCloseCovered3554 raw q b inside (outside true) states)
 (hOpenStates:∀seen cap,outside seen cap∈states∧hMachine.open1 seen cap∈states∧hMachine.open2 seen cap∈states)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (A.add i (A.mul (N 10) m)) T):
 OuterCoveredFrame3554 A P outside states K (beta E a z K) (N q) (N b) (A.mul (N 3) m) T origin W i width F m:=by
 let n:=A.mul (N 3) m
 let ρ:=outerExecEnv3474 A K a z (N q) (N b) n T origin W i width F m
 have hb:feval E (Arithmetic.push A.zero ρ) (outerCoveredD3554 outside states):=by
   apply (outerCoveredExact3554 A P outside states _ K a z (N q) (N b) n T origin W i width F m).mpr
   intro _
   rw [h0]
   refine ⟨i,le_refl A C _,add_ge_left A _ _,?_,false,false,?_,?_,hBase⟩
   · intro t hlo hhi;exact False.elim (lt_not_le A C _ _ hhi hlo)
   · simp
   · constructor
     · intro h;cases h
     · rintro ⟨s,L,hs,_,_⟩;exact False.elim (not_lt_zero A C s hs)
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) (outerCoveredD3554 outside states)):
   feval E (Arithmetic.push (A.succ k) ρ) (outerCoveredD3554 outside states):=by
   apply (outerCoveredExact3554 A P outside states _ K a z (N q) (N b) n T origin W i width F m).mpr
   intro hle
   have hlt:ltP A k K:=(succ_le_lt A C _ _).mp hle
   let d:=beta E a z k
   obtain ⟨r,hlo,hr,hCover,seen,cap,hSeen,hCap,hFrame⟩:=(outerCoveredExact3554 A P outside states k K a z (N q) (N b) n T origin W i width F m).mp hk (lt_le A _ _ hlt)
   obtain ⟨L,hAct,hNext⟩:=hedges k (lt_le_trans A C _ _ _ hlt hK)
   have hPay:=outerBudget3474 A P i r d L hr hAct.1
   have hEndPay:leP A (A.add i (A.mul (N 10) (A.add d L))) T:=
     le_trans A C _ _ _ (add_mono_left A C _ _ i (mul_mono_left A C _ _ (N 10) hAct.2.1)) hBudget
   have hp:leP A (next3_3442 A P (A.add (next3_3442 A P r) (A.mul (N 4) L))) T:=by
     rw [clausePayEq3474 A P];exact le_trans A C _ _ _ hPay hEndPay
   obtain ⟨r',ip,hit,cap',hh,hc,hrowlo,hrow,hip,hCover',hf⟩:=actualClauseCovered3554 A P raw q b (outside seen cap) (hMachine.open1 seen cap) (hMachine.open2 seen cap)
     inside (outside true) cap states (hMachine.outsideBound seen cap) (hMachine.open1Bound seen cap) (hMachine.open2Bound seen cap) (hMachine.insideBound cap)
     F m d L w width T origin r W (hNames k L hlt hAct) hAct.2.2 hTrace hInner hClose hWidth hTape hFrame (hMachine.openToken seen cap) (hOpenStates seen cap) hp
   have hh':hit=true:=hh.mpr (hHit k L hlt hAct)
   have hCap':cap'=true↔CapPrefix3474 A P F m (A.add d L) width:=
     hc.trans ((or_congr hCap Iff.rfl).trans (capUpdate3474 A P F m d L width hAct).symm)
   rw [hNext]
   refine ⟨r',le_trans A C _ _ _ hlo hrowlo,le_trans A C _ _ _ hrow hPay,?_,true,cap',?_,hCap',?_⟩
   · intro t hL hH
     by_cases ht:ltP A t r
     · exact hCover t hL ht
     · exact hCover' t (not_lt_le A C _ _ ht) hH
   · simp [(C).noZero k]
   · simp only [hh',if_true,hip hh'] at hf
     exact hf
 exact (outerCoveredExact3554 A P outside states K K a z (N q) (N b) n T origin W i width F m).mp
   (expanded_induction A C (outerCoveredD3554 outside states) ρ hb hs K) (le_refl A C _)

#print axioms outerPrefixCovered3554
end ATG.PAResearch.L3490

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3514
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem coveredNoExit3554(raw:List Bool)(q b:Nat)(states:List Nat)(h22:22<q)(hLive:∀s∈states,s<q)(hN:22∉states)
 (n T i W F:A.α)(hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hi:leP A i T)(hS:StateIn3514 A P (num M q) (num M b) n T i W states):
 ¬StateIn3514 A P (num M q) (num M b) n T i W [22,q]:=by
 obtain ⟨s,hs,hSt⟩:=hS
 rintro ⟨j,hj,hExit⟩
 have hq':leP A (num M q) (sc M (num M q)):=by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)
 have hS':leP A (num M s) (sc M (num M q)):=le_trans A C _ _ _ (lt_le A _ _ (numLt3362 A P s q (hLive s hs))) hq'
 have hj':leP A (num M j) (sc M (num M q)):=by
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
   rcases hj with rfl|rfl
   · exact le_trans A C _ _ _ (lt_le A _ _ (numLt3362 A P 22 q h22)) hq'
   · exact hq'
 obtain ⟨p,_,hu⟩:=(hTrace.shape i hi).1
 have he:s=j:=(numEq3370 A P s j).mp (((hu (num M s) hS').mp hSt).trans ((hu (num M j) hj').mp hExit).symm)
 subst j
 simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
 rcases hj with rfl|rfl
 · exact hN hs
 · exact (Nat.lt_irrefl _) (hLive _ hs)
#print axioms coveredNoExit3554
end ATG.PAResearch.L3554

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (beta)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "N" => num M
include P in
theorem validFirstMarker3554(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)(states:List Nat)
 (F m w width T origin i W:A.α)(hNon:m≠A.zero)
 (hF:(M).length F=sc M (A.mul (N 3) m))(hFM:(M).bit (A.mul (N 3) m) F)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hW:(M).length w=sc M width)(hWM:(M).bit width w)
 (hVal:GlobalRawVerifier M F w m)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)
 (hInner:CoveredClauseMachine3554 raw q b inside states)
 (hClose:ClauseCloseCovered3554 raw q b inside (outside true) states)
 (hOpenStates:∀seen cap,outside seen cap∈states∧hMachine.open1 seen cap∈states∧hMachine.open2 seen cap∈states)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (A.succ (A.add i (A.mul (N 10) m))) T)
 (h22:22<q)
 (hLive:∀s∈states,s<q)(hNo:22∉states)
 (hFinal:∀cap,StdVerifyRow3410 raw q b (outside true cap) 3 2 (if cap then q else 22) 2 (if cap then 1 else 2) 1):
 ∃r,leP A i r∧leP A r (A.succ (A.add i (A.mul (N 10) m)))∧
 (∀t,leP A i t→ltP A t r→¬StateIn3514 A P (N q) (N b) (A.mul (N 3) m) T t W [22,q])∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N q) (tokenIp3458 A P m) A.zero:=by
 have hNames:=validRange3490 A P F m w width hW hVal
 obtain ⟨hHit,hCap⟩:=(valInRange3482 A P F m w width hF hFM hGrammar hW hWM hNames).mp hVal
 have hB:leP A (A.add i (A.mul (N 10) m)) T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hBudget
 obtain ⟨count,a,z,h0,hEnd,hedges⟩:=outerWalk3474 A P F m hGrammar
 have hCount:count≠A.zero:=by intro he;rw [he,h0] at hEnd;exact hNon hEnd.symm
 have hProof:=outerPrefixCovered3554 A P raw q b inside outside states F m w width T origin i W count a z count h0 hedges
   (le_refl A C _) (fun j L hj hAct=>hNames _ L hAct.2.2) (fun j L hj hAct=>hHit _ L hAct.2.2)
   hTrace hMachine hInner hClose hOpenStates hWidth hTape hBase hB
 rw [hEnd] at hProof
 obtain ⟨r,hlo,hr,hCover,seen,cap,hSeen,hCap',hFrame⟩:=hProof
 have hs:seen=true:=hSeen.mpr hCount
 have hc:cap=true:=hCap'.mpr ((capGlobal3474 A P F m width).mpr hCap)
 rw [hs,hc] at hFrame
 have hlt:ltP A r T:=lt_le_trans A C _ _ _ ((lt_succ_le A C _ _).mpr hr) hBudget
 have hstep:=finalMarker3442 A P raw q b (outside true true) true (hMachine.outsideBound true true) h22
   (A.mul (N 3) m) T origin r W F hTrace hlt hTape.1 hFrame (hFinal true)
 have hR:leP A (sc M r) (A.succ (A.add i (A.mul (N 10) m))):=by
   rw [scEq3005 A P]
   obtain ⟨d,hd⟩:=hr;exact ⟨d,by rw [succ_add A C,hd]⟩
 refine ⟨sc M r,le_trans A C _ _ _ hlo (scLe3442 A P _),hR,?_,hstep⟩
 intro t hL hH
 have hT:leP A t T:=le_trans A C _ _ _ (lt_le A _ _ hH) (le_trans A C _ _ _ hR hBudget)
 rw [scEq3005 A P] at hH
 rcases (lt_succ_cases A C _ _).mp hH with ht|he
 · exact coveredNoExit3554 A P raw q b states h22 hLive hNo _ T t W F hTrace hT (hCover t hL ht)
 · subst t
   exact coveredNoExit3554 A P raw q b states h22 hLive hNo _ T r W F hTrace hT ⟨outside true true,(hOpenStates true true).1,hFrame.1⟩
#print axioms validFirstMarker3554
end ATG.PAResearch.L3554
