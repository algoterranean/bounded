import WidthPrelude3426
namespace ATG.PAResearch.L3426
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3378 ATG.PAResearch.L3386 ATG.PAResearch.L3394 ATG.PAResearch.L3402
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

open ATG.PAResearch.L3410
include P in
theorem widthTokenFromBlank3426(raw:List Bool)(q b:Nat)(hq:20<q)(n T W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTime:ltP A (A.add (rewindStart3410 A P n) (A.succ n)) T)
    (hSize:leP A (A.succ n) T)
    (hInit:InitCert3370 raw q b)(hEntry:StdEntry3378 raw q b)(hMeasure:StdMeasure3378 raw q b)
    (hBack:StdLenBack3386 raw q b)(hStay:StdLenBackInput3394 raw q b)
    (hStage3:StdStageUntouched3394 raw q b 3)(hStage4:StdStageUntouched3394 raw q b 4)
    (hStage6:StdStageUntouched3394 raw q b 6)(hCap:StdFirstCap3402 raw q b)
    (hCand3:StdCandidateWidth3402 raw q b 3)(hCand4:StdCandidateWidth3402 raw q b 4)
    (hCand6:StdCandidateWidth3402 raw q b 6)(hCand:StdCapCandidate3410 raw q b)
    (hSeal:StdSeal3410 raw q b)(hRewind:StdInputRewind3410 raw q b)
    (hWidth:StdWidthUntouched3426 raw q b 8∧StdWidthUntouched3426 raw q b 10∧StdWidthUntouched3426 raw q b 12)
    (hWidthSeal:StdWidthUntouched3426 raw q b 14∧StdWidthUntouched3426 raw q b 16)
    (hWidthRewind:StdWidthUntouched3426 raw q b 18):
    let row:=tokenRow3410 A P n
    WidthFrame3426 A P (num M q) (num M b) n T row W A.zero:=by
  let wRow:=A.succ (A.add (A.succ (A.add (num M 4) n)) n)
  let capRow:=sc M (sc M (sc M wRow))
  let vStart:=sc M (sc M capRow)
  have hv:leP A vStart T:=le_trans A C _ _ _ (add_ge_left A vStart (A.succ n)) (lt_le A _ _ hTime)
  have hs1L:ltP A (sc M capRow) vStart:=by
    change ltP A (sc M capRow) (sc M (sc M capRow))
    rw [scEq3005 A P (sc M capRow)];exact lt_self_succ A C _
  have hs1:ltP A (sc M capRow) T:=lt_le_trans A C _ _ _ hs1L hv
  have hCapL:ltP A capRow (sc M capRow):=by rw [scEq3005 A P capRow];exact lt_self_succ A C _
  have hs2L:ltP A (sc M (sc M wRow)) capRow:=by
    change ltP A (sc M (sc M wRow)) (sc M (sc M (sc M wRow)))
    rw [scEq3005 A P (sc M (sc M wRow))];exact lt_self_succ A C _
  have hs2:ltP A (sc M (sc M wRow)) T:=lt_le_trans A C _ _ _ hs2L
     (le_trans A C _ _ _ (lt_le A _ _ hCapL) (lt_le A _ _ hs1))
  have ho:leP A (M).one T:=by
    rw [oneNum3370 A P, numSucc2973 A P 0]
    exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr (succ_pos A C n)) hSize
  obtain ⟨hc,he⟩:=capCandidateFromBlank3410 A P raw q b (by omega) n T W F hTrace hs2 hSize
    hInit hEntry hMeasure hBack hStay hStage3 hStage4 hStage6 hCap hCand3 hCand4 hCand6 hCand
  have hSealBase:VerifierFrame3410 A P (num M q) (num M b) n T capRow W (num M 14) (sc M n) (M).one:=
    ⟨hc.1,hc.2.1,he.1,he.2⟩
  have hStart:=sealToInleft3410 A P raw q b hq n T capRow W F hTrace hs1 ho hSealBase hSeal

  let pre:=A.add (A.succ (A.add (num M 4) n)) n
  have hw0lt:ltP A wRow (sc M wRow):=by rw [scEq3005 A P];exact lt_self_succ A C _
  have hw1lt:ltP A (sc M wRow) (sc M (sc M wRow)):=by rw [scEq3005 A P (sc M wRow)];exact lt_self_succ A C _
  have hp:ltP A pre T:=lt_le_trans A C _ _ _ (lt_self_succ A C _)
    (le_trans A C _ _ _ (lt_le A _ _ hw0lt) (le_trans A C _ _ _ (lt_le A _ _ hw1lt) (lt_le A _ _ hs2)))
  obtain ⟨hst,hin,hhead,hMeasure',hStageHead,hStageCells⟩:=widthStageStable3394 A P raw q b (by omega) n T W F hTrace hp hSize
    hInit hEntry hMeasure hBack hStay hStage3 hStage4 hStage6
  have hHL:leP A (num M 2) T:=le_trans A C _ _ _ (numMono2965 A P 2 4 (by decide))
    (le_trans A C _ _ _ (add_ge_left A (num M 4) n)
      (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _))
        (le_trans A C _ _ _ (add_ge_left A (A.succ (A.add (num M 4) n)) n) (lt_le A _ _ hp))))
  have hc0:CapFrame3402 A P 0 (num M q) (num M b) n T wRow W:=by
    refine ⟨hst,?_,hStageHead,hHL,?_⟩
    · rw [scEq3005 A P];exact hin
    · intro p hp;simpa [capCell3402] using hStageCells p hp
  have hwCap:=widthCap3426 A P raw q b (by omega) n T wRow W F hTrace hs2 hSize hCap hWidth hc0 ⟨hhead,hMeasure'⟩
  have hwSeal:=widthSeal3426 A P raw q b hq n T capRow W F hTrace hs1 ho hSize hSealBase hwCap hSeal hWidthSeal
  exact widthRewind3426 A P raw q b hq n T vStart W F hTrace hRewind hWidthRewind hTime hSize hStart hwSeal

#print axioms widthTokenFromBlank3426
end ATG.PAResearch.L3426
