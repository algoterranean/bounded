import SignedRoster3602
import PaidRoster3594
import InitialReady3602
import MeasureEntry3378
import WidthStable3394
import CandidateFromBlank3402
namespace ATG.PAResearch.L3378
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 3

noncomputable def reentryHead3610(total j:A.α):A.α:=by
 classical
 exact if j=num M 4 then sc M total else A.zero
noncomputable def reentryCell3610(total j p:A.α):A.α:=by
 classical
 exact if j=num M 4 then
   if p=A.zero∨p=sc M total then num M 2 else if leP A p total then num M 1 else A.zero
 else A.zero

def ReentryFrame3610(q b n T start W total:A.α):Prop:=
 Frame3378 A P q b n T start (num M 3) A.zero W (reentryHead3610 A P total) (reentryCell3610 A P total)

include P in
theorem entryMeasureReentry3610(raw:List Bool)(q b:Nat)(hq:4<q)(n T start W F total:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A start T)(hFrame:ReentryFrame3610 A P (num M q) (num M b) n T start W total)(hEntry:StdEntry3378 raw q b):
    (M).bit (stateAtI M (num M q) (num M b) n T (sc M start) (num M 4)) W∧
    (M).bit (inputAtI M (num M q) (num M b) n T (sc M start) (M).one) W∧
    (M).bit (headAtI M (num M q) (num M b) n T (sc M start) J (M).one) W∧
    pairAtI M W (cellAtI M (num M q) (num M b) n T (sc M start) J A.zero) (num M 2):=by
  classical
  have hFrame':Frame3378 A P (num M q) (num M b) n T start (num M 3) A.zero W
    (reentryHead3610 A P total) (reentryCell3610 A P total):=hFrame
  obtain ⟨hDest,hIn,hWr,hMv⟩:=hEntry
  have hInput:inputSymbolI M n A.zero (num M 0) F:=Or.inl ⟨rfl,rfl⟩
  have hIp:leP A A.zero (sc M n):=zero_le A C _
  have hSc(j:Nat)(hj:j<4):reentryCell3610 A P total (num M j) (reentryHead3610 A P total (num M j))=num M 0:=by
    simp [reentryHead3610,reentryCell3610,numEq3370 A P,show j≠4 by omega]
    rfl
  have hSc4:reentryCell3610 A P total (num M 4) (reentryHead3610 A P total (num M 4))=num M 2:=by
    simp [reentryHead3610,reentryCell3610]
  obtain ⟨hWork,hNext,hState⟩:=scan3378 A P raw q b 3 4 0 0 0 0 0 2 n T start A.zero W F _ _
    (by omega) (by omega) hTrace hi hFrame' hInput hIp
    (hSc 0 (by decide)) (hSc 1 (by decide)) (hSc 2 (by decide)) (hSc 3 (by decide)) hSc4 hDest
  let r:=num M (stdScan3362 3 0 0 0 0 0 2)
  let e:=embedWord2973 A raw
  have hIA:pairAtI M e (actionAtI M (num M q) (num M b) r (num M 5)) (num M 2):=by
    unfold r e;rw [actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hIn
  have hWA:pairAtI M e (actionAtI M (num M q) (num M b) r J) (num M 2):=by
    unfold r e;rw [actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hWr
  have hMA:pairAtI M e (actionAtI M (num M q) (num M b) r ((M).add (sc M (num M 5)) J)) (num M 2):=by
    unfold r e;rw [moveField3370 A P,actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hMv
  obtain ⟨act,_,hact,p,_,hp,hmove⟩:=hNext
  have he:act=num M 2:=pairUnique3229 A P e _ _ _ hact hIA
  subst act
  have hp1:p=(M).one:=by
    apply inputMoveUnique3269 A P A.zero p (M).one (num M 2) (sc M n) hmove
    exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨(strictPA3085 A P _ _).mpr (by rw [scEq3005 A P];exact succ_pos A C _), (zero_add A C _).symm⟩⟩)
  subst p
  have hj:=tapeLt3370 A P 3 (by decide)
  obtain ⟨_,hh,_⟩:=hFrame.2.2 J hj
  have hh0:reentryHead3610 A P total J=A.zero:=by simp [reentryHead3610,numEq3370 A P]
  rw [hh0] at hh
  obtain ⟨np,_,hn,hm,hu⟩:=chosenWork3330 A P (num M q) (num M b) n T start r e W J A.zero (num M 2) (num M 2)
    hj (hTrace.shape start (lt_le A _ _ hi)) hWork (zero_le A C _) hh hWA hMA
  have hn1:np=(M).one:=moveUnique3269 A P _ _ _ _ hm (Or.inr (Or.inr ⟨rfl,(zero_add A C _).symm⟩))
  subst np
  have hNew:pairAtI M W (cellAtI M (num M q) (num M b) n T (sc M start) J A.zero) (num M 2):=(hu A.zero (zero_le A C _)).1 rfl
  exact ⟨hState,hp,hn,hNew⟩
#print axioms entryMeasureReentry3610
end ATG.PAResearch.L3378

namespace ATG.PAResearch.L3402
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3362 ATG.PAResearch.L3378 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3394
open ATG.PAResearch.L3378 ATG.PAResearch.L3554
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2
noncomputable section
open Classical
include P in
theorem candidateFromReentry3610(raw:List Bool)(q b:Nat)(hq:8<q)(n T start W F total:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTime:ltP A (A.add (A.succ (A.add (A.succ start) n)) n) T)
    (hSize:leP A (A.succ n) T)
    (hFrame:ReentryFrame3610 A P (num M q) (num M b) n T start W total)(hEntry:StdEntry3378 raw q b)(hMeasure:StdMeasure3378 raw q b)
    (hBack:StdLenBack3386 raw q b)(hStay:StdLenBackInput3394 raw q b)
    (hCand3:StdCandidateWidth3402 raw q b 3)(hCand4:StdCandidateWidth3402 raw q b 4)
    (hCand6:StdCandidateWidth3402 raw q b 6):
    let row:=A.succ (A.add (A.succ (A.add (A.succ start) n)) n)
    let q':=num M q
    let b':=num M b
    (M).bit (headAtI M q' b' n T row J (M).one) W∧
    ∀p,leP A p T→pairAtI M W (cellAtI M q' b' n T row J p) (candidateCell3402 A P p):=by
  classical
  let q':=num M q;let b':=num M b;let e:=embedWord2973 A raw
  let r0:=start;let r1:=A.succ start
  let rEnd:=A.add r1 n;let r2:=A.succ rEnd;let r3:=A.succ (A.add r2 n)
  let s:=A.succ n
  have hr3:leP A r3 T:=(succ_le_lt A C _ _).mpr hTime
  have hr2:leP A r2 T:=le_trans A C _ _ _ (add_ge_left A r2 n)
     (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hr3)
  have hr1:leP A r1 T:=le_trans A C _ _ _ (add_ge_left A r1 n)
     (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hr2)
  have hr0:ltP A r0 T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) hr1
  have ho:leP A (M).one T:=by
    rw [oneNum3370 A P,numSucc2973 A P 0]
    exact le_trans A C _ _ _ (succMono3594 A P _ _ (zero_le A C _)) hSize
  unfold ReentryFrame3610 at hFrame
  obtain ⟨_,hH0,hC0⟩:=hFrame.2.2 J (tapeLt3370 A P 2 (by decide))
  have hH0':(M).bit (headAtI M q' b' n T r0 J A.zero) W:=by
    simpa [reentryHead3610,numEq3370 A P] using hH0
  have hC0'(p:A.α)(hp:leP A p T):pairAtI M W (cellAtI M q' b' n T r0 J p) A.zero:=by
    simpa [reentryCell3610,numEq3370 A P] using hC0 p hp
  obtain ⟨hH1,_,hWrite1,hK1⟩:=candidateWidthStep3402 A P raw q b 3 (by omega) n T r0 A.zero A.zero W F A.zero
    hTrace hr0 (zero_le A C _) (zero_le A C _) hFrame.1 hFrame.2.1 hH0' (hC0' A.zero (zero_le A C _)) hCand3
  simp at hH1 hWrite1
  rw [show sc M A.zero=(M).one from zero_add A C _,scEq3005 A P r0] at hH1
  rw [scEq3005 A P r0] at hWrite1 hK1
  have hC1(p:A.α)(hp:leP A p T):pairAtI M W (cellAtI M q' b' n T r1 J p) (if p=A.zero then num M 2 else A.zero):=by
    by_cases he:p=A.zero
    · subst p;simp only [if_true];exact hWrite1
    · simp only [he,if_false]
      have hh:=hK1 p hp he
      exact (pairTransport3245 A P W W _ _ A.zero hh.1 hh.2).mp (hC0' p hp)
  obtain ⟨hs,hi,hh,hw⟩:=entryMeasureReentry3610 A P raw q b (by omega) n T r0 W F total hTrace hr0 hFrame hEntry
  rw [scEq3005 A P r0] at hs hi hh hw
  have hBase:MeasureCore3386 A P A.zero n q' b' T r1 W:=by
    unfold MeasureCore3386;rw [(C).add0]
    refine ⟨hs,hi,hh,?_,?_⟩
    · intro p hp;exact False.elim (not_lt_zero A C _ hp)
    · rcases hw with ⟨he,_,_⟩|⟨he,_,_⟩|⟨_,h0,h1⟩
      · exact False.elim ((digitSeparation3269 A P).2.1 he.symm)
      · exact False.elim ((digitSeparation3269 A P).2.2 he.symm)
      · exact ⟨h0,h1⟩
  have hFEnd:leP A rEnd T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hr2
  have hFS(k:A.α)(hk:ltP A k n):
      ∃ip,leP A ip (sc M n)∧(M).bit (stateAtI M q' b' n T (A.add r1 k) (num M 4)) W∧
        (M).bit (inputAtI M q' b' n T (A.add r1 k) ip) W∧(4=4→ip≠sc M n):=by
    obtain ⟨hs,hin,_,_,_⟩:=measureAllAt3394 A P raw q b (by omega) n T r1 W F k hTrace hMeasure hFEnd hSize (lt_le A _ _ hk) hBase
    have hl:ltP A (sc M k) (sc M n):=by rw [scEq3005 A P k,scEq3005 A P n];exact (lt_succ_le A C _ _).mpr ((succ_le_lt A C _ _).mpr hk)
    refine ⟨sc M k,lt_le A _ _ hl,hs,?_,fun _=>((strictPA3085 A P _ _).mpr hl).2⟩
    rw [scEq3005 A P];exact hin
  have hSF:=stableCandidateSegment3402 A P raw q b 4 (by omega) (by decide) n n T r1 W F (M).one hTrace hCand4 hFEnd ho hFS hH1
  have hCend(p:A.α)(hp:leP A p T):pairAtI M W (cellAtI M q' b' n T rEnd J p) (if p=A.zero then num M 2 else A.zero):=by
    have hh:=hSF.2 p hp
    exact (pairTransport3245 A P W W _ _ _ hh.1 hh.2).mp (hC1 p hp)
  have hRead:pairAtI M W (cellAtI M q' b' n T rEnd J (M).one) A.zero:=by
    have he:(M).one≠A.zero:=(digitSeparation3269 A P).1.symm
    simpa only [he,if_false] using hCend (M).one ho
  obtain ⟨hsEnd,hinEnd,_,_,_⟩:=measureAll3386 A P raw q b (by omega) n T r1 W F hTrace hMeasure hFEnd hSize hBase
  have hInEnd:(M).bit (inputAtI M q' b' n T rEnd (sc M n)) W:=by rw [scEq3005 A P];exact hinEnd
  obtain ⟨hH2,_,hWrite2,hK2⟩:=candidateWidthStep3402 A P raw q b 4 (by omega) n T rEnd (sc M n) (M).one W F A.zero hTrace
    (lt_le_trans A C _ _ _ (lt_self_succ A C _) hr2) ho (le_refl A C _) hsEnd hInEnd hSF.1 hRead hCand4
  simp at hH2 hWrite2
  rw [scEq3005 A P rEnd] at hH2 hWrite2 hK2
  have hC2(p:A.α)(hp:leP A p T):pairAtI M W (cellAtI M q' b' n T r2 J p) (candidateCell3402 A P p):=by
    by_cases he:p=(M).one
    · subst p;simp [candidateCell3402];exact hWrite2
    · have hh:=hK2 p hp he
      have hv:pairAtI M W (cellAtI M q' b' n T r2 J p) (if p=A.zero then num M 2 else A.zero):=
        (pairTransport3245 A P W W _ _ _ hh.1 hh.2).mp (hCend p hp)
      simpa [candidateCell3402,he] using hv
  obtain ⟨hs2,hi2,hh2,hslots,hleft,hright⟩:=measureExit3386 A P raw q b (by omega) n T r1 W F hTrace hMeasure
    (lt_le_trans A C _ _ _ (lt_self_succ A C _) hr2) hSize hBase
  have hBBase:BackWidthCore3394 A P A.zero n q' b' n T r2 W:=by
    refine ⟨n,zero_add A C _,?_⟩;rw [(C).add0];exact ⟨hs2,hi2,hh2,hslots,hleft,hright⟩
  have hRankE:Eval M (fun i=>if i=0 then q' else b') (fun _=>W) rankFormula:=by
    have hr:=hTrace.static.1;rw [renameSformula_eval] at hr;exact hr
  have hRank:RankLocal3229 A P q' b' W:=(rankExact3229 A P _ _ _).mp hRankE
  have hBT:=embeddedLenBack3386 A P raw W q b (by omega) hRank hBack
  have hIT:=embeddedInputStay3394 A P raw q b hStay
  have hBS(k:A.α)(hk:ltP A k s):
      ∃ip,leP A ip (sc M n)∧(M).bit (stateAtI M q' b' n T (A.add r2 k) (num M 6)) W∧
        (M).bit (inputAtI M q' b' n T (A.add r2 k) ip) W∧(6=4→ip≠sc M n):=by
    obtain ⟨_,_,hst,hin,_,_⟩:=backAllAt3394 A P n q' b' n T r2 e W F (num M 8) k hTrace hBT hIT
      (numLt3362 A P 6 q (by omega)) (lt_le A _ _ hTime) hSize ((lt_succ_le A C _ _).mp hk) hBBase
    refine ⟨sc M n,le_refl A C _,hst,?_,by omega⟩
    rw [scEq3005 A P];exact hin
  have hr23:A.add r2 s=r3:=(C).addS _ _
  have hSB:=stableCandidateSegment3402 A P raw q b 6 (by omega) (by decide) s n T r2 W F (M).one hTrace hCand6
    (by rw [hr23];exact hr3) ho hBS hH2
  rw [hr23] at hSB
  exact ⟨hSB.1,fun p hp=>(pairTransport3245 A P W W _ _ _ (hSB.2 p hp).1 (hSB.2 p hp).2).mp (hC2 p hp)⟩
#print axioms candidateFromReentry3610
end
end ATG.PAResearch.L3402

namespace ATG.PAResearch.L3394
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3362 ATG.PAResearch.L3378 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3269 ATG.PAResearch.L3245
open ATG.PAResearch.L3514 ATG.PAResearch.L3554
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 4

-- Combining exact all-model state coverage with the literal untouched
-- tape induction. Stage4's [2,1,2] cap survives the entire actual
-- measurement+rewind from blank through consume_start.
include P in
theorem widthReentryCoverage3610(raw:List Bool)(q b:Nat)(hq:8<q)(n T start W F total:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTime:ltP A (A.add (A.succ (A.add (A.succ start) n)) n) T)
    (hSize:leP A (A.succ n) T)
    (hFrame:ReentryFrame3610 A P (num M q) (num M b) n T start W total)(hEntry:StdEntry3378 raw q b)(hMeasure:StdMeasure3378 raw q b)
    (hBack:StdLenBack3386 raw q b)(hStay:StdLenBackInput3394 raw q b)
    :
    let row:=A.succ (A.add (A.succ (A.add (A.succ start) n)) n)
    let q':=num M q
    let b':=num M b
    (M).bit (stateAtI M q' b' n T row (num M 8)) W∧
    (M).bit (inputAtI M q' b' n T row (A.succ n)) W∧
    (M).bit (headAtI M q' b' n T row (num M 3) A.zero) W∧
    Measured3394 A P q' b' n T row n W∧
    leP A start row∧
    ∀t,leP A start t→ltP A t row→StateIn3514 A P q' b' n T t W [3,4,6]:=by
  let q':=num M q
  let b':=num M b
  let e:=embedWord2973 A raw
  let r0:=start
  let r1:=A.succ start
  let r2:=A.succ (A.add r1 n)
  let r3:=A.succ (A.add r2 n)
  let s:=A.succ n
  let h:=num M 2
  have hr3:leP A r3 T:=(succ_le_lt A C _ _).mpr hTime
  have hr2:leP A r2 T:=le_trans A C _ _ _ (add_ge_left A r2 n)
     (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hr3)
  have hr1:leP A r1 T:=le_trans A C _ _ _ (add_ge_left A r1 n)
     (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hr2)
  have hr0:ltP A r0 T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) hr1
  obtain ⟨hs,hi,hh,hw⟩:=entryMeasureReentry3610 A P raw q b (by omega) n T r0 W F total hTrace hr0 hFrame hEntry
  rw [scEq3005 A P r0] at hs hi hh hw
  have hBase:MeasureCore3386 A P A.zero n q' b' T r1 W:=by
    unfold MeasureCore3386
    rw [(C).add0]
    refine ⟨hs,hi,hh,?_,?_⟩
    · intro p hp;exact False.elim (not_lt_zero A C _ hp)
    · rcases hw with ⟨he,_,_⟩|⟨he,_,_⟩|⟨_,h0,h1⟩
      · exact False.elim ((digitSeparation3269 A P).2.1 he.symm)
      · exact False.elim ((digitSeparation3269 A P).2.2 he.symm)
      · exact ⟨h0,h1⟩
  have hFEnd:leP A (A.add r1 n) T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hr2
  have hFState(k:A.α)(hk:ltP A k s):
      (M).bit (stateAtI M q' b' n T (A.add r1 k) (num M 4)) W:=
    (measureAllAt3394 A P raw q b (by omega) n T r1 W F k hTrace hMeasure hFEnd hSize ((lt_succ_le A C _ _).mp hk) hBase).1
  have hr12:A.add r1 s=r2:=(C).addS _ _
  obtain ⟨hs2,hi2,hh2,hslots,hleft,hright⟩:=measureExit3386 A P raw q b (by omega) n T r1 W F hTrace hMeasure
    (lt_le_trans A C _ _ _ (lt_self_succ A C _) hr2) hSize hBase
  have hBBase:BackWidthCore3394 A P A.zero n q' b' n T r2 W:=by
    refine ⟨n,zero_add A C _,?_⟩
    rw [(C).add0]
    exact ⟨hs2,hi2,hh2,hslots,hleft,hright⟩
  have hRankE:Eval M (fun i=>if i=0 then q' else b') (fun _=>W) rankFormula:=by
    have hr:=hTrace.static.1;rw [renameSformula_eval] at hr;exact hr
  have hRank:RankLocal3229 A P q' b' W:=(rankExact3229 A P _ _ _).mp hRankE
  have hBT:=embeddedLenBack3386 A P raw W q b (by omega) hRank hBack
  have hIT:=embeddedInputStay3394 A P raw q b hStay
  have hBState(k:A.α)(hk:ltP A k s):
      (M).bit (stateAtI M q' b' n T (A.add r2 k) (num M 6)) W:=by
    obtain ⟨_,_,hs,_,_,_⟩:=backAllAt3394 A P n q' b' n T r2 e W F (num M 8) k hTrace hBT hIT
      (numLt3362 A P 6 q (by omega)) (lt_le A _ _ hTime) hSize ((lt_succ_le A C _ _).mp hk) hBBase
    exact hs
  have hr23:A.add r2 s=r3:=(C).addS _ _
  obtain ⟨hstate,hin,hhead,hwidth⟩:=backExit3394 A P n q' b' n T r2 e W F (num M 8) hTrace hBT hIT
    (numLt3362 A P 6 q (by omega)) hTime hSize hBBase
  have h01:leP A start r1:=lt_le A _ _ (lt_self_succ A C _)
  have h12:leP A r1 r2:=by rw [←hr12];exact add_ge_left A _ _
  have h23:leP A r2 r3:=by rw [←hr23];exact add_ge_left A _ _
  refine ⟨hstate,hin,hhead,hwidth,le_trans A C _ _ _ h01 (le_trans A C _ _ _ h12 h23),?_⟩
  intro t ht hT
  rcases (le_lt_or_eq A C _ _).mp ht with hlt|he
  · have ht1:leP A r1 t:=(succ_le_lt A C _ _).mpr hlt
    by_cases ht2:ltP A t r2
    · obtain ⟨k,hk⟩:=ht1
      subst t
      have hk':ltP A k s:=by rw [←hr12] at ht2;exact add_lt_cancel_left A C _ _ _ ht2
      exact ⟨4,by simp,hFState k hk'⟩
    · have ht2':leP A r2 t:=not_lt_le A C _ _ ht2
      obtain ⟨k,hk⟩:=ht2'
      subst t
      have hk':ltP A k s:=by change ltP A (A.add r2 k) r3 at hT;rw [←hr23] at hT;exact add_lt_cancel_left A C _ _ _ hT
      exact ⟨6,by simp,hBState k hk'⟩
  · subst t;exact ⟨3,by simp,hFrame.1⟩
#print axioms widthReentryCoverage3610
end ATG.PAResearch.L3394

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3410 ATG.PAResearch.L3506
open ATG.PAResearch.L3434 ATG.PAResearch.L3514 ATG.PAResearch.L3402 ATG.PAResearch.L3386 ATG.PAResearch.L3394 ATG.PAResearch.L3498 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3378 ATG.PAResearch.L3321
open ATG.PAResearch.L3538
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 7000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M

include P in
theorem readyFromReentry3610(raw:List Bool)(q b:Nat)(hq:8<q)(n T start W F total:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hTime:ltP A (A.add (A.succ (A.add (A.succ start) n)) n) T)
 (hSize:leP A (A.succ n) T)(hCapSize:leP A (sc M total) T)
 (hFrame:ReentryFrame3610 A P (N q) (N b) n T start W total)
 (hEntry:StdEntry3378 raw q b)(hMeasure:StdMeasure3378 raw q b)
 (hBack:StdLenBack3386 raw q b)(hStay:StdLenBackInput3394 raw q b)
 (hCand3:StdCandidateWidth3402 raw q b 3)(hCand4:StdCandidateWidth3402 raw q b 4)(hCand6:StdCandidateWidth3402 raw q b 6)
 (hQuiet0:∀s∈[3,4,6],StdQuietTape3538 raw q b s 0 true)
 (hQuiet4:∀s∈[3,4,6],StdQuietTape3538 raw q b s 4 true):
 Ready3594 A P (N q) (N b) n T (A.succ (A.add (A.succ (A.add (A.succ start) n)) n)) W
    (A.succ A.zero) A.zero (sc M n) A.zero total total:=by
 let row:=A.succ (A.add (A.succ (A.add (A.succ start) n)) n)
 have hRow:leP A row T:=(succ_le_lt A C _ _).mpr hTime
 have h1T:leP A (N 1) T:=by rw [numSucc2973 A P 0];exact le_trans A C _ _ _ (succMono3594 A P _ _ (zero_le A C _)) hSize
 have hOne:N 1=A.succ A.zero:=numSucc2973 A P 0
 have hSC0:sc M A.zero=N 1:=by rw [scEq3005 A P];exact hOne.symm
 have hWone:(M).one=N 1:=oneNum3370 A P
 obtain ⟨hState,hInput,hWH,hMeasured,hOrder,hCoverage⟩:=
   widthReentryCoverage3610 A P raw q b hq n T start W F total hTrace hTime hSize hFrame hEntry hMeasure hBack hStay
 obtain ⟨hCandHead,hCandCells⟩:=candidateFromReentry3610 A P raw q b hq n T start W F total hTrace hTime hSize hFrame hEntry hMeasure hBack hStay hCand3 hCand4 hCand6
 unfold ReentryFrame3610 at hFrame
 obtain ⟨_,hCH0,hCC0⟩:=hFrame.2.2 (N 4) (tapeLt3370 A P 4 (by decide))
 obtain ⟨_,hFH0,hFC0⟩:=hFrame.2.2 (N 0) (tapeLt3370 A P 0 (by decide))
 have hF0:FlagZero3530 A P (N q) (N b) n T start W A.zero:=by
   refine ⟨?_,?_⟩
   · simpa [reentryHead3610,numEq3370 A P] using hFH0
   · simpa [reentryCell3610,numEq3370 A P] using hFC0 A.zero (zero_le A C _)
 have hCH:(M).bit (headAtI M (N q) (N b) n T start (N 4) (sc M total)) W:=by
   simpa [reentryHead3610] using hCH0
 have hCap0:CapTape3522 A P (N q) (N b) n T start W total total:=by
   refine ⟨?_,?_,?_⟩
   · simpa [reentryCell3610] using hCC0 A.zero (zero_le A C _)
   · simpa [reentryCell3610] using hCC0 (sc M total) hCapSize
   · intro p hp hpt
     have hpT:leP A p T:=le_trans A C _ _ _ hpt (le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hCapSize)
     have hn:p≠A.zero:=((strictPA3085 A P _ _).mpr hp).2.symm
     have hs:p≠sc M total:=by
       intro he;rw [he,scEq3005 A P] at hpt;exact lt_not_le A C _ _ (lt_self_succ A C _) hpt
     refine ⟨fun _=>?_,fun h=>False.elim (lt_not_le A C _ _ h hpt)⟩
     simpa [reentryCell3610,hn,hs,hpt] using hCC0 p hpT
 have hLive:∀s∈[3,4,6],s<q:=by
   intro s hs;simp only [List.mem_cons,List.not_mem_nil,or_false] at hs;rcases hs with rfl|rfl|rfl <;> omega
 obtain ⟨hFlag,hCapHead,hCap⟩:=controlByCoverage3578 A P raw q b [3,4,6] n T start row W F A.zero total total hTrace hRow hOrder (zero_le A C _) hCapSize hCoverage hLive hQuiet0 hQuiet4 hF0 hCH hCap0
 have hCandidate:Candidate3498 A P (A.succ A.zero) A.zero:=by
   have he:embedWord2973 A [true]=A.succ A.zero:=by
     simp only [embedWord2973,if_true,prependBit,(C).mul0,zero_add A C,oneA]
   unfold Candidate3498
   have hl:(M).length (embedWord2973 A [true])=A.succ A.zero:=by
     simpa only [List.nil_append,List.length_nil,Nat.zero_add,numSucc2973 A P 0] using embedMarkedLength2973 A P []
   rwa [he] at hl
 have hBase:CapEcho3522 A P (N q) (N b) n T row row W (N 8) (sc M n) (sc M total):=
   ⟨hState,by rwa [scEq3005 A P],hCapHead,fun _ _=>⟨Iff.rfl,Iff.rfl⟩⟩
 have hTape:WitnessTape3434 A P (N q) (N b) n T row W (A.succ A.zero) A.zero:=by
   refine ⟨?_,?_,fun p hp=>False.elim (not_lt_zero A C _ hp)⟩
   · simpa [candidateCell3402] using hCandCells A.zero (zero_le A C _)
   · rw [hSC0]
     simpa [candidateCell3402,hWone] using hCandCells (N 1) h1T
 have hBlank:BlankTail3514 A P (N q) (N b) n T row W A.zero:=by
   intro p hp hpt
   have hn:p≠A.zero:=fun he=>not_lt_zero A C _ (he ▸ hp)
   have hm:p≠(M).one:=by intro he;rw [he,hSC0,hWone] at hp;exact lt_irrefl A C _ hp
   simpa [candidateCell3402,hn,hm,show N 0=A.zero from rfl] using hCandCells p hpt
 refine ⟨hRow,zero_le A C _,le_refl A C _,le_refl A C _,hCandidate,hBase,?_,hWH,hFlag,hCap,hTape,hBlank,hMeasured⟩
 rwa [hSC0,←hWone]
#print axioms readyFromReentry3610
end ATG.PAResearch.L3554

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3402
open ATG.PAResearch.L3498 ATG.PAResearch.L3506 ATG.PAResearch.L3418
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
def SpentFrame3610(F q b n T row W fh total:A.α):Prop:=
 ∃width ip,leP A width n∧leP A ip (sc M n)∧
   CapEcho3522 A P q b n T row row W (N 5) ip A.zero∧
   (M).bit (headAtI M q b n T row (N 2) (sc M width)) W∧
   (M).bit (headAtI M q b n T row (N 3) width) W∧
   WitnessTape3434 A P q b n T row W (A.succ total) width∧
   BlankTail3514 A P q b n T row W width∧Measured3394 A P q b n T row n W∧
   FlagZero3530 A P q b n T row W fh∧CapTape3522 A P q b n T row W total A.zero∧Rejected3602 A P F total

include P in
theorem spentFrameExit3610(raw:List Bool)(q b:Nat)(hq:35<q)
 (F m T W fh total start:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hf:leP A fh T)(hp:leP A (sc M total) T)(hm:leP A (sc M (A.mul (N 3) m)) T)
 (hCapTable:StdCapConsume3522 raw q b)(hSpent:StdCapRow3402 raw q b 10 2 5 2 1)
 (hOther:StdCapOther3530 raw q b)(hFlag8:StdFlagQuiet3530 raw q b 8)(hFlag10:StdFlagQuiet3530 raw q b 10)
 (hRoster:SignedRoster3602 A P F total (N q) (N b) (A.mul (N 3) m) T W fh total start (stepBudget3594 A P total (A.mul (N 3) m) m))
 (hAll:leP A (A.add start (A.mul (A.succ total) (stepBudget3594 A P total (A.mul (N 3) m) m))) T):
 let n:=A.mul (N 3) m
 let B:=stepBudget3594 A P total n m
 ∃r,leP A r (A.add start (A.mul (A.succ total) B))∧
   (SignedTerminal3602 A P F (N q) (N b) n T r W∨
    SpentFrame3610 A P F (N q) (N b) n T r W fh total):=by
 dsimp only
 let n:=A.mul (N 3) m
 let B:=stepBudget3594 A P total n m
 obtain ⟨row,hrow,hBranch⟩:=hRoster
 have hEnd:leP A (A.add row B) (A.add start (A.mul (A.succ total) B)):=by
   rw [succ_mul A C,←add_assoc A C]
   exact addMono3594 A P _ _ _ _ hrow (le_refl A C _)
 rcases hBranch with hTerm|⟨hRejected,width,ip,remain,hCount,hReady⟩
 · exact ⟨row,le_trans A C _ _ _ (add_ge_left A _ _) hEnd,Or.inl hTerm⟩
 · have he:remain=A.zero:=add_cancel_left A C _ _ _ (hCount.trans ((C).add0 _).symm)
   subst remain
   obtain ⟨hRow,hWN,hip,hRem,hCandidate,hBase,hCHead,hWH,hFlag,hCap,hTape,hBlank,hMeasured⟩:=hReady
   have hWidth:leP A (sc M width) T:=le_trans A C _ _ _ (by simp only [scEq3005 A P];exact succMono3594 A P _ _ hWN) hm
   have hw:leP A width T:=le_trans A C _ _ _ (by simp only [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hWidth
   have hT:leP A (A.add row B) T:=le_trans A C _ _ _ hEnd hAll
   obtain ⟨hCapEnd,hBudget,hMore,hBound⟩:=stepHorizon3594 A P row total width ip m total n T (le_refl A C _) hWN hip hT
   have hSeek:ltP A (seekRow3530 A row total) T:=lt_le_trans A C _ _ _ (lt_self_succ A C _)
      (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hCapEnd))
   have hEx:=spentEnvelope3530 A P raw q b (by omega) n T row W F ip total (sc M width) width fh hTrace hSeek hip hp hWidth hw hf
     hCap hBase hCHead hWH hFlag hCapTable hSpent hOther hFlag8 hFlag10
   have hP:leP A (A.succ (seekRow3530 A row total)) (paidRow3530 A row total):=by
     unfold paidRow3530 pivotRow3530
     exact le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
   have hPaid:leP A (paidRow3530 A row total) (testBound3594 A P row total width ip m):=by
     unfold testBound3594 testEntry3522
     exact le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (add_ge_left A _ _)
      (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (add_ge_left A _ _)
      (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _)))))))
   have hTestGe:leP A (testBound3594 A P row total width ip m) (sc M (sc M (sc M (A.add (testBound3594 A P row total width ip m) width)))):=by
     simp only [scEq3005 A P]
     exact le_trans A C _ _ _ (add_ge_left A _ _) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (lt_le A _ _ (lt_self_succ A C _))))
   have hLocal:leP A (A.succ (seekRow3530 A row total)) (A.add row B):=
     le_trans A C _ _ _ hP (le_trans A C _ _ _ hPaid (le_trans A C _ _ _ hTestGe hBound))
   obtain ⟨hTape',hBlank'⟩:=quietCandidate3538 A P _ _ _ _ _ _ _ _ _ hEx.2.2.1.1.2 hWidth hTape hBlank
   have hMeasure':=measuredTransport3514 A P _ _ _ _ _ _ _ hm hEx.2.2.1.2.2 hMeasured
   exact ⟨A.succ (seekRow3530 A row total),le_trans A C _ _ _ hLocal hEnd,
     Or.inr ⟨width,ip,hWN,hip,⟨hEx.1.1,hEx.1.2.1,hEx.1.2.2.1,fun _ _=>⟨Iff.rfl,Iff.rfl⟩⟩,
       hEx.2.2.1.1.1,hEx.2.2.1.2.1,hTape',hBlank',hMeasure',hEx.2.2.2,hEx.2.1,hRejected⟩⟩
#print axioms spentFrameExit3610
end ATG.PAResearch.L3554

namespace ATG.PAResearch.L3426
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2
local notation "K" => num M 0

-- Literal old verifier row: selected input symbol and candidate trit,
-- all other work scans unrestricted. Actual old input/work moves.
def StdFlagCandidateRow3610(raw:List Bool)(q b s a tr wd dst wr mv im:Nat):Prop:=
  ∀w1 w3 w4:Nat,w1≤2→w3≤2→w4≤2→
    let r:=stdScan3362 s a wd w1 tr w3 w4
    beValue (stdDest3362 raw q b r)=dst∧
    StdPair3362 raw (stdAction3362 q b r 2) wr∧
    StdPair3362 raw (stdAction3362 q b r 8) mv∧
    StdPair3362 raw (stdAction3362 q b r 5) im

include P in
theorem flagCandidateLive3610(raw:List Bool)(q b s a0 tr wd dst wr mv im:Nat)(hs:s<q)(hd:dst≤q+1)
    (n T i ip h wh W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)(ho:leP A h T)(hip0:leP A ip (sc M n))
    (hSt:(M).bit (stateAtI M (num M q) (num M b) n T i (num M s)) W)
    (hIn:(M).bit (inputAtI M (num M q) (num M b) n T i ip) W)
    (hSym:inputSymbolI M n ip (num M a0) F)
    (hHead:(M).bit (headAtI M (num M q) (num M b) n T i J h) W)
    (hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i J h) (num M tr))
    (hWH:leP A wh T)
    (hWHead:(M).bit (headAtI M (num M q) (num M b) n T i K wh) W)
    (hWRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i K wh) (num M wd))
    (hTable:StdFlagCandidateRow3610 raw q b s a0 tr wd dst wr mv im):
    let q':=num M q
    let b':=num M b
    let e:=embedWord2973 A raw
    ∃r,workI M q' b' n T i r e W∧
      pairAtI M e (actionAtI M q' b' r J) (num M wr)∧
      pairAtI M e (actionAtI M q' b' r ((M).add (sc M (num M 5)) J)) (num M mv)∧
      (M).bit (stateAtI M q' b' n T (sc M i) (num M dst)) W∧
      nextInputI M q' b' n T i r ip e W∧
      pairAtI M e (actionAtI M q' b' r (num M 5)) (num M im):=by
  let q':=num M q
  let b':=num M b
  let e:=embedWord2973 A raw
  let S:=num M s
  have hSL:ltP A S q':=numLt3362 A P s q hs
  have hShape:=hTrace.shape i (lt_le A _ _ hi)
  obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q' b' n T i e W F).mp (hTrace.step i hi)
  obtain ⟨p,_,hstU⟩:=hShape.1
  have hsB:leP A S (sc M q'):=le_trans A C _ _ _ (lt_le A _ _ hSL) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
  have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hSt).symm
  subst st
  obtain ⟨ip0,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hSL)
  obtain ⟨p,_,hIpU⟩:=hShape.2.1
  have hipEq:ip0=ip:=((hIpU ip0 hip).mp hib).trans ((hIpU ip hip0).mp hIn).symm
  subst ip0
  have hAE:a=num M a0:=inputSymbolUnique3269 A P n ip a (num M a0) F ha' hSym
  subst a
  obtain ⟨old,hold,hOld,hVal⟩:=hread.2.2.1
  obtain ⟨p,_,_,hp⟩:=(hShape.2.2 J (lt_le A _ _ (tapeLt3370 A P 2 (by decide))) ((strictPA3085 A P _ _).mpr (tapeLt3370 A P 2 (by decide)))).1
  have he:old=h:=((hp old hold).mp hOld).trans ((hp h ho).mp hHead).symm
  subst old
  have he:w2=num M tr:=pairUnique3229 A P W _ _ _ hVal hRead
  subst w2
  obtain ⟨v3,hv3,e3⟩:=finiteIndex2973 A P w3 2 hw3
  obtain ⟨v1,hv1,e1⟩:=finiteIndex2973 A P w1 2 hw1
  obtain ⟨v4,hv4,e4⟩:=finiteIndex2973 A P w4 2 hw4
  obtain ⟨old3,hold3,hOld3,hVal3⟩:=hread.1
  obtain ⟨p,_,_,hp3⟩:=(hShape.2.2 K (lt_le A _ _ (tapeLt3370 A P 0 (by decide))) ((strictPA3085 A P _ _).mpr (tapeLt3370 A P 0 (by decide)))).1
  have he3:old3=wh:=((hp3 old3 hold3).mp hOld3).trans ((hp3 wh hWH).mp hWHead).symm
  subst old3
  have he3:w0=num M wd:=pairUnique3229 A P W _ _ _ hVal3 hWRead
  subst w0
  subst w3;subst w1;subst w4
  let r:=stdScan3362 s a0 wd v1 tr v3 v4
  have hScan:scanRowI M S (num M a0) (num M wd) (num M v1) (num M tr) (num M v3) (num M v4)=num M r:=scanNum3362 A P s a0 wd v1 tr v3 v4
  have hrBound:=scanBound3237 A P S q' (num M a0) (num M wd) (num M v1) (num M tr) (num M v3) (num M v4) hSL ha hw0 hw1 hw2 hw3 hw4
  rw [hScan] at hwork hnext hni hrBound
  obtain ⟨hD,hW,hM,hI⟩:=hTable v1 v3 v4 hv1 hv3 hv4
  have hwr:pairAtI M e (actionAtI M q' b' (num M r) J) (num M wr):=by
    rw [actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hW
  have hmv:pairAtI M e (actionAtI M q' b' (num M r) ((M).add (sc M (num M 5)) J)) (num M mv):=by
    rw [moveField3370 A P,actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hM
  have hia:pairAtI M e (actionAtI M q' b' (num M r) (num M 5)) (num M im):=by
    rw [actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hI
  have hRankE:Eval M (fun i=>if i=0 then q' else b') (fun _=>W) rankFormula:=by
    have hr:=hTrace.static.1;rw [renameSformula_eval] at hr;exact hr
  have hRank:RankLocal3229 A P q' b' W:=(rankExact3229 A P _ _ _).mp hRankE
  obtain ⟨st,hst,hstBit,hBits⟩:=hnext
  have hActual:destRel3229 A P q' b' e W (num M r) st:=⟨by rw [←scEq3005 A P];exact hst,
    fun j hj=>hBits j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)⟩
  have hEq:=codeDestCopies3237 A P q' b' e W W (num M r) st (num M dst) hTrace.static hTrace.static hrBound hActual
    (embeddedDest3362 A P raw W q b r dst hd hRank hD)
  exact ⟨num M r,hwork,hwr,hmv,hEq ▸ hstBit,hni,hia⟩

include P in
theorem flagCandidateStep3610(raw:List Bool)(q b s a0 tr wd dst wr mv im:Nat)(hs:s<q)(hd:dst≤q+1)
    (n T i ip ip' h h' wh W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)(ho:leP A h T)(hip:leP A ip (sc M n))
    (hSt:(M).bit (stateAtI M (num M q) (num M b) n T i (num M s)) W)
    (hIn:(M).bit (inputAtI M (num M q) (num M b) n T i ip) W)
    (hSym:inputSymbolI M n ip (num M a0) F)
    (hHead:(M).bit (headAtI M (num M q) (num M b) n T i J h) W)
    (hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i J h) (num M tr))
    (hWH:leP A wh T)
    (hWHead:(M).bit (headAtI M (num M q) (num M b) n T i K wh) W)
    (hWRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i K wh) (num M wd))
    (hTable:StdFlagCandidateRow3610 raw q b s a0 tr wd dst wr mv im)
    (hMove:moveI M h h' (num M mv))
    (hIMove:inputMoveI M ip ip' (num M im) (sc M n)):
    let q':=num M q
    let b':=num M b
    (M).bit (stateAtI M q' b' n T (sc M i) (num M dst)) W∧
    (M).bit (inputAtI M q' b' n T (sc M i) ip') W∧
    (M).bit (headAtI M q' b' n T (sc M i) J h') W∧
    leP A h' T∧
    pairAtI M W (cellAtI M q' b' n T (sc M i) J h) (num M wr)∧
    ∀p,leP A p T→p≠h→
       ((M).bit (cellAtI M q' b' n T i J p) W↔(M).bit (cellAtI M q' b' n T (sc M i) J p) W)∧
       ((M).bit (sc M (cellAtI M q' b' n T i J p)) W↔(M).bit (sc M (cellAtI M q' b' n T (sc M i) J p)) W):=by
  obtain ⟨r,hWork,hWr,hMv,hState,hNext,hIA⟩:=flagCandidateLive3610 A P raw q b s a0 tr wd dst wr mv im hs hd n T i ip h wh W F hTrace hi ho hip hSt hIn hSym hHead hRead hWH hWHead hWRead hTable
  obtain ⟨ia,_,hIa,p,_,hInput,hmI⟩:=hNext
  have he:ia=num M im:=pairUnique3229 A P (embedWord2973 A raw) _ _ _ hIa hIA
  subst ia
  have he:p=ip':=inputMoveUnique3269 A P _ _ _ _ _ hmI hIMove
  subst p
  obtain ⟨new,hn,hNew,hm,hCells⟩:=chosenWork3330 A P (num M q) (num M b) n T i r (embedWord2973 A raw) W
    J h (num M wr) (num M mv) (tapeLt3370 A P 2 (by decide)) (hTrace.shape i (lt_le A _ _ hi)) hWork ho hHead hWr hMv
  have he:new=h':=moveUnique3269 A P _ _ _ _ hm hMove
  subst new
  exact ⟨hState,hInput,hNew,hn,(hCells h ho).1 rfl,fun p hp he=>(hCells p hp).2 he⟩
#print axioms flagCandidateLive3610
#print axioms flagCandidateStep3610
end ATG.PAResearch.L3426

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3402
open ATG.PAResearch.L3498 ATG.PAResearch.L3506 ATG.PAResearch.L3418
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
def ClearCandidatePrefix3610(q b n T row W x width head ip:A.α):Prop:=
 (M).bit (stateAtI M q b n T row (N 7)) W∧
 (M).bit (inputAtI M q b n T row ip) W∧
 (M).bit (headAtI M q b n T row (N 2) head) W∧
 pairAtI M W (cellAtI M q b n T row (N 2) A.zero) (N 2)∧
 (∀p,ltP A p head→
   ((M).bit p x→pairAtI M W (cellAtI M q b n T row (N 2) (sc M p)) (N 1))∧
   (¬(M).bit p x→pairAtI M W (cellAtI M q b n T row (N 2) (sc M p)) (N 0)))∧
 (∀p,ltP A head p→leP A p T→pairAtI M W (cellAtI M q b n T row (N 2) p) (N 0))

include P in
theorem clearCandidateEntry3610(raw:List Bool)(q b:Nat)(hq:8<q)
 (n T row W F x width ip fh:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A row T)(hip:leP A ip (sc M n))(hWidth:leP A (sc M width) T)(hf:leP A fh T)
 (hState:(M).bit (stateAtI M (N q) (N b) n T row (N 5)) W)
 (hInput:(M).bit (inputAtI M (N q) (N b) n T row ip) W)
 (hHead:(M).bit (headAtI M (N q) (N b) n T row (N 2) (sc M width)) W)
 (hTape:WitnessTape3434 A P (N q) (N b) n T row W x width)
 (hBlank:BlankTail3514 A P (N q) (N b) n T row W width)
 (hFlag:FlagZero3530 A P (N q) (N b) n T row W fh)
 (hTable:∀a:Nat,a≤3→StdFlagCandidateRow3610 raw q b 5 a 2 0 7 0 0 1):
 ClearCandidatePrefix3610 A P (N q) (N b) n T (sc M row) W x width width ip:=by
 obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
 have hMove:moveI M (sc M width) width (N 0):=Or.inl ⟨rfl,Or.inr rfl⟩
 have hIM:inputMoveI M ip ip (N 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 obtain ⟨hSt,hIn,hHead',hWB,hWritten,hKeep⟩:=flagCandidateStep3610 A P raw q b 5 a 2 0 7 0 0 1 (by omega) (by omega)
   n T row ip ip (sc M width) width fh W F hTrace hi hWidth hip hState hInput hSym hHead hTape.2.1
   hf hFlag.1 hFlag.2 (hTable a ha) hMove hIM
 have hZeroNe:A.zero≠sc M width:=by
   rw [scEq3005 A P];exact Ne.symm ((C).noZero _)
 have h0:=hKeep A.zero (zero_le A C _) hZeroNe
 refine ⟨hSt,hIn,hHead',(pairTransport3245 A P W W _ _ _ h0.1 h0.2).mp hTape.1,?_,?_⟩
 · intro p hp
   have hLess:ltP A (sc M p) (sc M width):=by
     rw [scEq3005 A P,scEq3005 A P];exact (succLt3498 A P _ _).mpr hp
   have hB:leP A (sc M p) T:=le_trans A C _ _ _ (lt_le A _ _ hLess) hWidth
   have hNe:sc M p≠sc M width:=((strictPA3085 A P _ _).mpr hLess).2
   have hk:=hKeep (sc M p) hB hNe
   exact ⟨fun hb=>(pairTransport3245 A P W W _ _ _ hk.1 hk.2).mp ((hTape.2.2 p hp).1 hb),
          fun hb=>(pairTransport3245 A P W W _ _ _ hk.1 hk.2).mp ((hTape.2.2 p hp).2 hb)⟩
 · intro p hp hpt
   have hpp:leP A (sc M width) p:=by rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hp
   rcases (le_lt_or_eq A C _ _).mp hpp with hl|he
   · have hk:=hKeep p hpt (((strictPA3085 A P _ _).mpr hl).2.symm)
     exact (pairTransport3245 A P W W _ _ _ hk.1 hk.2).mp (hBlank p hl hpt)
   · exact he ▸ hWritten
#print axioms clearCandidateEntry3610
end ATG.PAResearch.L3554

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3402
open ATG.PAResearch.L3498 ATG.PAResearch.L3506 ATG.PAResearch.L3418
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
include P in
theorem clearCandidateAdvance3610(raw:List Bool)(q b:Nat)(hq:9<q)
 (n T row W F x width head ip:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A row T)(hip:leP A ip (sc M n))(hSize:leP A (sc M head) T)
 (hBase:ClearCandidatePrefix3610 A P (N q) (N b) n T row W x width (sc M head) ip)
 (hTable:∀a tr:Nat,a≤3→tr≤1→StdVerifyRow3410 raw q b 7 a tr 7 0 0 1):
 ClearCandidatePrefix3610 A P (N q) (N b) n T (sc M row) W x width head ip:=by
 obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
 have hl:ltP A head (sc M head):=by rw [scEq3005 A P];exact lt_self_succ A C _
 obtain ⟨tr,htr,hRead⟩:∃tr:Nat,tr≤1∧pairAtI M W (cellAtI M (N q) (N b) n T row (N 2) (sc M head)) (N tr):=by
   by_cases h:(M).bit head x
   · exact ⟨1,by decide,((hBase.2.2.2.2.1 head hl).1 h)⟩
   · exact ⟨0,by decide,((hBase.2.2.2.2.1 head hl).2 h)⟩
 have hMove:moveI M (sc M head) head (N 0):=Or.inl ⟨rfl,Or.inr rfl⟩
 have hIM:inputMoveI M ip ip (N 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 obtain ⟨hSt,hIn,hH,hh,hWritten,hKeep⟩:=verifyStep3410 A P raw q b 7 a tr 7 0 0 1 (by omega) (by omega)
   n T row ip ip (sc M head) head W F hTrace hi hSize hip hBase.1 hBase.2.1 hSym hBase.2.2.1 hRead (hTable a tr ha htr) hMove hIM
 have hNe:A.zero≠sc M head:=by rw [scEq3005 A P];exact Ne.symm ((C).noZero _)
 have h0:=hKeep A.zero (zero_le A C _) hNe
 refine ⟨hSt,hIn,hH,(pairTransport3245 A P W W _ _ _ h0.1 h0.2).mp hBase.2.2.2.1,?_,?_⟩
 · intro p hp
   have hl':ltP A (sc M p) (sc M head):=by
      rw [scEq3005 A P,scEq3005 A P];exact (succLt3498 A P _ _).mpr hp
   have hb:leP A (sc M p) T:=le_trans A C _ _ _ (lt_le A _ _ hl') hSize
   have hne:sc M p≠sc M head:=((strictPA3085 A P _ _).mpr hl').2
   have hk:=hKeep (sc M p) hb hne
   have hp':ltP A p (sc M head):=lt_trans A C _ _ _ hp hl
   exact ⟨fun h=>(pairTransport3245 A P W W _ _ _ hk.1 hk.2).mp ((hBase.2.2.2.2.1 p hp').1 h),
     fun h=>(pairTransport3245 A P W W _ _ _ hk.1 hk.2).mp ((hBase.2.2.2.2.1 p hp').2 h)⟩
 · intro p hp hpt
   have hpp:leP A (sc M head) p:=by rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hp
   rcases (le_lt_or_eq A C _ _).mp hpp with hl'|he
   · have hk:=hKeep p hpt (((strictPA3085 A P _ _).mpr hl').2.symm)
     exact (pairTransport3245 A P W W _ _ _ hk.1 hk.2).mp (hBase.2.2.2.2.2 p hl' hpt)
   · exact he ▸ hWritten

include P in
theorem clearCandidateExit3610(raw:List Bool)(q b:Nat)(hq:9<q)
 (n T row W F x width ip:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A row T)(hip:leP A ip (sc M n))
 (hBase:ClearCandidatePrefix3610 A P (N q) (N b) n T row W x width A.zero ip)
 (hTable:∀a:Nat,a≤3→StdVerifyRow3410 raw q b 7 a 2 9 0 1 1):
 (M).bit (stateAtI M (N q) (N b) n T (sc M row) (N 9)) W∧
 (M).bit (inputAtI M (N q) (N b) n T (sc M row) ip) W∧
 (M).bit (headAtI M (N q) (N b) n T (sc M row) (N 2) A.zero) W∧
 ∀p,leP A p T→pairAtI M W (cellAtI M (N q) (N b) n T (sc M row) (N 2) p) (N 0):=by
 obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
 have hm:moveI M A.zero A.zero (N 1):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 have hIM:inputMoveI M ip ip (N 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 obtain ⟨hSt,hIn,hH,_,hWritten,hKeep⟩:=verifyStep3410 A P raw q b 7 a 2 9 0 1 1 (by omega) (by omega)
   n T row ip ip A.zero A.zero W F hTrace hi (zero_le A C _) hip hBase.1 hBase.2.1 hSym
   hBase.2.2.1 hBase.2.2.2.1 (hTable a ha) hm hIM
 refine ⟨hSt,hIn,hH,?_⟩
 intro p hp
 rcases zero_or_succ A C p with he|⟨k,he⟩
 · subst p;exact hWritten
 · have hp':ltP A A.zero p:=he.symm ▸ succ_pos A C k
   have hne:p≠A.zero:=((strictPA3085 A P _ _).mpr hp').2.symm
   have hk:=hKeep p hp hne
   exact (pairTransport3245 A P W W _ _ _ hk.1 hk.2).mp (hBase.2.2.2.2.2 p hp' hp)
#print axioms clearCandidateAdvance3610
#print axioms clearCandidateExit3610
end ATG.PAResearch.L3554
