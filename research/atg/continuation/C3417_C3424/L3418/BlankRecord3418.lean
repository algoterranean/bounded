import EmptyFirstRecord3418
import FixedStatic3362
import FirstRecord3229
namespace ATG.PAResearch.L3418
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3378 ATG.PAResearch.L3386 ATG.PAResearch.L3394 ATG.PAResearch.L3402
open ATG.PAResearch.L3410
open ATG.TwoSorted PaperI.NativeSATCode PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P


-- The actual arbitrary-model history exists by literal PA grid
-- construction; not an independently supplied terminal witness.
include P in
theorem emptyRecordExists3418(raw rank:List Bool)(q b:Nat)(hq:25<q)
    (hStatic:Eval listModel (fixedNums3362 q b) (fixedWords3362 raw rank) (staticFormula .decision))
    (hInit:InitCert3370 (raw++[true]) q b)(hEntry:StdEntry3378 (raw++[true]) q b)(hMeasure:StdMeasure3378 (raw++[true]) q b)
    (hBack:StdLenBack3386 (raw++[true]) q b)(hStay:StdLenBackInput3394 (raw++[true]) q b)
    (hStage3:StdStageUntouched3394 (raw++[true]) q b 3)(hStage4:StdStageUntouched3394 (raw++[true]) q b 4)
    (hStage6:StdStageUntouched3394 (raw++[true]) q b 6)(hCap:StdFirstCap3402 (raw++[true]) q b)
    (hCand3:StdCandidateWidth3402 (raw++[true]) q b 3)(hCand4:StdCandidateWidth3402 (raw++[true]) q b 4)
    (hCand6:StdCandidateWidth3402 (raw++[true]) q b 6)(hCand:StdCapCandidate3410 (raw++[true]) q b)
    (hSeal:StdSeal3410 (raw++[true]) q b)(hRewind:StdInputRewind3410 (raw++[true]) q b)
    (hEcho:StdCandidateWidth3402 (raw++[true]) q b 18)(hEmpty:StdEmptyVerifier3410 (raw++[true]) q b):

    ∃W,Eval M (stepEnvI M (num M q) (num M b) A.zero (num M 15) A.zero A.zero)
      (stringsI M (embedWord2973 A (raw++[true])) W (embedWord2973 A [true])) (firstRecord true):=by
  have hF:(M).length (embedWord2973 A [true])=A.succ A.zero:=by
    simpa only [List.nil_append, List.length_nil,Nat.zero_add,numSucc2973 A P 0] using embedMarkedLength2973 A P []
  obtain ⟨W,hTrace⟩:=fixedTrace3362 A P raw rank q b A.zero (num M 15) (embedWord2973 A [true]) hStatic hF
  exact ⟨W,emptyFirstRecord3418 A P (raw++[true]) q b hq W _ hTrace hInit hEntry hMeasure hBack hStay hStage3 hStage4 hStage6 hCap hCand3 hCand4 hCand6 hCand hSeal hRewind hEcho hEmpty⟩
#print axioms emptyRecordExists3418
end ATG.PAResearch.L3418
