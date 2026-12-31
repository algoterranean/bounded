import FirstCap3402
namespace ATG.PAResearch.L3402
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3378 ATG.PAResearch.L3386 ATG.PAResearch.L3394
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 4

-- Actual phase state14 is verifier seal, after 2n+9 physical rows from
-- blank. This is first cap consumption, not yet old Val whole execution.
include P in
theorem capFromBlank3402(raw:List Bool)(q b:Nat)(hq:14≤q)(n T W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTime:ltP A (sc M (sc M (A.succ (A.add (A.succ (A.add (num M 4) n)) n)))) T)
    (hSize:leP A (A.succ n) T)
    (hInit:InitCert3370 raw q b)(hEntry:StdEntry3378 raw q b)(hMeasure:StdMeasure3378 raw q b)
    (hBack:StdLenBack3386 raw q b)(hStay:StdLenBackInput3394 raw q b)
    (hStage3:StdStageUntouched3394 raw q b 3)(hStage4:StdStageUntouched3394 raw q b 4)
    (hStage6:StdStageUntouched3394 raw q b 6)(hCap:StdFirstCap3402 raw q b):
    CapFrame3402 A P 3 (num M q) (num M b) n T (sc M (sc M (sc M (A.succ (A.add (A.succ (A.add (num M 4) n)) n))))) W:=by
  let pre:=A.add (A.succ (A.add (num M 4) n)) n
  let row:=A.succ pre
  have h01:ltP A row (sc M row):=by rw [scEq3005 A P];exact lt_self_succ A C _
  have h12:ltP A (sc M row) (sc M (sc M row)):=by rw [scEq3005 A P (sc M row)];exact lt_self_succ A C _
  have hr:leP A row T:=le_trans A C _ _ _ (lt_le A _ _ h01)
    (le_trans A C _ _ _ (lt_le A _ _ h12) (lt_le A _ _ hTime))
  have hp:ltP A pre T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) hr
  obtain ⟨hs,hi,_,_,hh,hCells⟩:=widthStageStable3394 A P raw q b (by omega) n T W F hTrace hp hSize hInit hEntry hMeasure hBack hStay hStage3 hStage4 hStage6
  have hHL:leP A (num M 2) T:=le_trans A C _ _ _ (numMono2965 A P 2 4 (by decide))
    (le_trans A C _ _ _ (add_ge_left A (num M 4) n)
      (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (add_ge_left A (A.succ (A.add (num M 4) n)) n) (lt_le A _ _ hp))))
  have hBase:CapFrame3402 A P 0 (num M q) (num M b) n T row W:=by
    refine ⟨hs,?_,hh,hHL,?_⟩
    · rw [scEq3005 A P];exact hi
    · intro p hp
      simpa [capCell3402] using hCells p hp
  exact firstCapThree3402 A P raw q b hq n T row W F hTrace hTime hCap hBase
#print axioms capFromBlank3402
end ATG.PAResearch.L3402
