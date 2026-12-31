import RewindPhase3410
namespace ATG.PAResearch.L3410
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3378 ATG.PAResearch.L3386 ATG.PAResearch.L3394 ATG.PAResearch.L3402
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

noncomputable def oldSealRow3410(n:A.α):A.α:=
  sc M (sc M (sc M (A.succ (A.add (A.succ (A.add (num M 4) n)) n))))
noncomputable def rewindStart3410(n:A.α):A.α:=sc M (sc M (oldSealRow3410 A P n))
noncomputable def tokenRow3410(n:A.α):A.α:=A.succ (A.add (rewindStart3410 A P n) (A.succ n))

-- Same whole packed history from blank, through width, initial cap,
-- actual old seal/left/rewind to token scanner state20. Actual
-- empty candidate remains [2,2] and head0, input at first body bit.
include P in
theorem tokenEntry3410(raw:List Bool)(q b:Nat)(hq:20<q)(n T W F:A.α)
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
    (hEcho:StdCandidateWidth3402 raw q b 18):
    let row:=tokenRow3410 A P n
    VerifierFrame3410 A P (num M q) (num M b) n T row W (num M 20) (M).one A.zero:=by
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
  exact rewindFrame3410 A P raw q b hq n T vStart W F hTrace hRewind hEcho hTime hStart

#print axioms tokenEntry3410
end ATG.PAResearch.L3410
