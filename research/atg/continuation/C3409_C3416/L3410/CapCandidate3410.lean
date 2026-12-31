import CapFromBlank3402
import CandidateFromBlank3402
namespace ATG.PAResearch.L3410
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3378 ATG.PAResearch.L3386 ATG.PAResearch.L3402
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

def EmptyCandidate3410(q b n T row W:A.α):Prop:=
  (M).bit (headAtI M q b n T row J (M).one) W∧
  ∀p,leP A p T→pairAtI M W (cellAtI M q b n T row J p) (candidateCell3402 A P p)

-- Genuine selected candidate-echo row with a state outside marker-write
-- states3/4. Same cell values and head; no model-frame hypothesis on
-- any of the other work tapes or any chosen scan tuple.
include P in
theorem echoCandidate3410(raw:List Bool)(q b z:Nat)(hz:z<q)(hz3:z≠3)(hz4:z≠4)
    (n T i W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)(ho:leP A (M).one T)
    (hSt:(M).bit (stateAtI M (num M q) (num M b) n T i (num M z)) W)
    (hIn:(M).bit (inputAtI M (num M q) (num M b) n T i (sc M n)) W)
    (hTable:StdCandidateWidth3402 raw q b z)
    (hOld:EmptyCandidate3410 A P (num M q) (num M b) n T i W):
    EmptyCandidate3410 A P (num M q) (num M b) n T (sc M i) W:=by
  classical
  have hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i J (M).one) (num M 2):=by
    simpa [candidateCell3402] using hOld.2 (M).one ho
  obtain ⟨hh,_,hw,hKeep⟩:=candidateWidthStep3402 A P raw q b z hz n T i (sc M n) (M).one W F (num M 2)
    hTrace hi ho (le_refl A C _) hSt hIn hOld.1 hRead hTable
  simp only [hz3,if_false] at hh
  have hN:¬(z=3∨z=4∧sc M n=sc M n):=fun he=>he.elim hz3 (fun he=>hz4 he.1)
  simp only [hN,if_false] at hw
  refine ⟨hh,fun p hp=>?_⟩
  by_cases he:p=(M).one
  · subst p
    simpa [candidateCell3402] using hw
  · have hh:=hKeep p hp he
    exact (pairTransport3245 A P W W _ _ _ hh.1 hh.2).mp (hOld.2 p hp)

def StdCapCandidate3410(raw:List Bool)(q b:Nat):Prop:=
  StdCandidateWidth3402 raw q b 8∧StdCandidateWidth3402 raw q b 10∧StdCandidateWidth3402 raw q b 12

-- Same physical trace carries exact first cap frame and exact empty
-- candidate through each of the three actual cap consumption rows.
include P in
theorem capCandidateThree3410(raw:List Bool)(q b:Nat)(hq:14≤q)
    (n T i W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (ht:ltP A (sc M (sc M i)) T)(ho:leP A (M).one T)
    (hCap:StdFirstCap3402 raw q b)(hCand:StdCapCandidate3410 raw q b)
    (hBase:CapFrame3402 A P 0 (num M q) (num M b) n T i W)
    (hEmpty:EmptyCandidate3410 A P (num M q) (num M b) n T i W):
    CapFrame3402 A P 3 (num M q) (num M b) n T (sc M (sc M (sc M i))) W∧
    EmptyCandidate3410 A P (num M q) (num M b) n T (sc M (sc M (sc M i))) W:=by
  have h12:ltP A (sc M i) (sc M (sc M i)):=by rw [scEq3005 A P (sc M i)];exact lt_self_succ A C _
  have h01:ltP A i (sc M i):=by rw [scEq3005 A P];exact lt_self_succ A C _
  have h1L:ltP A (sc M i) T:=lt_le_trans A C _ _ _ h12 (lt_le A _ _ ht)
  have h0L:ltP A i T:=lt_le_trans A C _ _ _ h01 (lt_le A _ _ h1L)
  have hC1:=firstCapAdvance3402 A P raw q b 0 hq (by decide) n T i W F hTrace h0L hCap hBase
  have hE1:=echoCandidate3410 A P raw q b 8 (by omega) (by decide) (by decide) n T i W F hTrace h0L ho
    hBase.1 hBase.2.1 hCand.1 hEmpty
  have hC2:=firstCapAdvance3402 A P raw q b 1 hq (by decide) n T (sc M i) W F hTrace h1L hCap hC1
  have hE2:=echoCandidate3410 A P raw q b 10 (by omega) (by decide) (by decide) n T (sc M i) W F hTrace h1L ho
    hC1.1 hC1.2.1 hCand.2.1 hE1
  have hC3:=firstCapAdvance3402 A P raw q b 2 hq (by decide) n T (sc M (sc M i)) W F hTrace ht hCap hC2
  have hE3:=echoCandidate3410 A P raw q b 12 (by omega) (by decide) (by decide) n T (sc M (sc M i)) W F hTrace ht ho
    hC2.1 hC2.2.1 hCand.2.2 hE2
  exact ⟨hC3,hE3⟩

-- Completed actual prelude, same genuine trace, initial candidate and
-- cap frame at old verifier seal. No firstRecord/termination claimed.
include P in
theorem capCandidateFromBlank3410(raw:List Bool)(q b:Nat)(hq:14≤q)(n T W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTime:ltP A (sc M (sc M (A.succ (A.add (A.succ (A.add (num M 4) n)) n)))) T)
    (hSize:leP A (A.succ n) T)
    (hInit:InitCert3370 raw q b)(hEntry:StdEntry3378 raw q b)(hMeasure:StdMeasure3378 raw q b)
    (hBack:StdLenBack3386 raw q b)(hStay:StdLenBackInput3394 raw q b)
    (hStage3:StdStageUntouched3394 raw q b 3)(hStage4:StdStageUntouched3394 raw q b 4)
    (hStage6:StdStageUntouched3394 raw q b 6)(hCap:StdFirstCap3402 raw q b)
    (hCand3:StdCandidateWidth3402 raw q b 3)(hCand4:StdCandidateWidth3402 raw q b 4)
    (hCand6:StdCandidateWidth3402 raw q b 6)(hCand:StdCapCandidate3410 raw q b):
    let row:=sc M (sc M (sc M (A.succ (A.add (A.succ (A.add (num M 4) n)) n))))
    CapFrame3402 A P 3 (num M q) (num M b) n T row W∧
    EmptyCandidate3410 A P (num M q) (num M b) n T row W:=by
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
  have ho:leP A (M).one T:=by
    rw [oneNum3370 A P];exact le_trans A C _ _ _ (numMono2965 A P 1 2 (by decide)) hHL
  have hBase:CapFrame3402 A P 0 (num M q) (num M b) n T row W:=by
    refine ⟨hs,?_,hh,hHL,?_⟩
    · rw [scEq3005 A P];exact hi
    · intro p hp
      simpa [capCell3402] using hCells p hp
  have hEmpty:EmptyCandidate3410 A P (num M q) (num M b) n T row W:=
    candidateFromBlank3402 A P raw q b (by omega) n T W F hTrace hp hSize hInit hEntry hMeasure hBack hStay hCand3 hCand4 hCand6
  exact capCandidateThree3410 A P raw q b hq n T row W F hTrace hTime ho hCap hCand hBase hEmpty

#print axioms echoCandidate3410
#print axioms capCandidateThree3410
#print axioms capCandidateFromBlank3410
end ATG.PAResearch.L3410
