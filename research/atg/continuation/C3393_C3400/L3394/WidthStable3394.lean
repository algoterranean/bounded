import TapeStablePhase3394
import WidthCoverage3394
namespace ATG.PAResearch.L3394
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3362 ATG.PAResearch.L3378 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3269 ATG.PAResearch.L3245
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
theorem widthStageStable3394(raw:List Bool)(q b:Nat)(hq:8<q)(n T W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTime:ltP A (A.add (A.succ (A.add (num M 4) n)) n) T)
    (hSize:leP A (A.succ n) T)
    (hInit:InitCert3370 raw q b)(hEntry:StdEntry3378 raw q b)(hMeasure:StdMeasure3378 raw q b)
    (hBack:StdLenBack3386 raw q b)(hStay:StdLenBackInput3394 raw q b)
    (hStage3:StdStageUntouched3394 raw q b 3)(hStage4:StdStageUntouched3394 raw q b 4)
    (hStage6:StdStageUntouched3394 raw q b 6):
    let row:=A.succ (A.add (A.succ (A.add (num M 4) n)) n)
    let q':=num M q
    let b':=num M b
    (M).bit (stateAtI M q' b' n T row (num M 8)) W∧
    (M).bit (inputAtI M q' b' n T row (A.succ n)) W∧
    (M).bit (headAtI M q' b' n T row (num M 3) A.zero) W∧
    Measured3394 A P q' b' n T row n W∧
    (M).bit (headAtI M q' b' n T row J (num M 2)) W∧
    ∀p,leP A p T→pairAtI M W (cellAtI M q' b' n T row J p) (initCell3370 A P 3 J p):=by
  let q':=num M q
  let b':=num M b
  let e:=embedWord2973 A raw
  let r0:=num M 3
  let r1:=num M 4
  let r2:=A.succ (A.add r1 n)
  let r3:=A.succ (A.add r2 n)
  let s:=A.succ n
  let h:=num M 2
  have hr3:leP A r3 T:=(succ_le_lt A C _ _).mpr hTime
  have hr2:leP A r2 T:=le_trans A C _ _ _ (add_ge_left A r2 n)
     (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hr3)
  have hr1:leP A r1 T:=le_trans A C _ _ _ (add_ge_left A r1 n)
     (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hr2)
  have hr0:ltP A r0 T:=lt_le_trans A C _ _ _ (numLt3362 A P 3 4 (by decide)) hr1
  have ho:leP A h T:=le_trans A C _ _ _ (lt_le A _ _ (numLt3362 A P 2 3 (by decide))) (lt_le A _ _ hr0)
  have hFrame:=initReach3370 A P raw q b (by omega) n T W F hTrace (lt_le A _ _ hr0) hInit
  obtain ⟨_,hH0,hC0⟩:=hFrame.2.2 J (tapeLt3370 A P 4 (by decide))
  have hH0':(M).bit (headAtI M q' b' n T r0 J h) W:=by
    simpa [initHead3370,h] using hH0
  obtain ⟨hH1,hK1⟩:=stageUntouched3394 A P raw q b 3 (by omega) n T r0 h W F hTrace hr0 ho hFrame.1 hH0' hStage3
  have hr01:sc M r0=r1:=scNum3370 A P 3
  rw [hr01] at hH1 hK1
  obtain ⟨hs,hi,hh,hw⟩:=entryMeasure3378 A P raw q b (by omega) n T W F hTrace hr0 (lt_le A _ _ hr0) hInit hEntry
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
  have hS2:=stableSegment3394 A P raw q b 4 (by omega) s n T r1 W F h hTrace hStage4 (by rw [hr12];exact hr2) ho hFState hH1
  rw [hr12] at hS2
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
  have hS3:=stableSegment3394 A P raw q b 6 (by omega) s n T r2 W F h hTrace hStage6 (by rw [hr23];exact hr3) ho hBState hS2.1
  rw [hr23] at hS3
  obtain ⟨hstate,hin,hhead,hwidth⟩:=backExit3394 A P n q' b' n T r2 e W F (num M 8) hTrace hBT hIT
    (numLt3362 A P 6 q (by omega)) hTime hSize hBBase
  refine ⟨hstate,hin,hhead,hwidth,hS3.1,fun p hp=>?_⟩
  have h0:=hK1 p hp
  have h1:=hS2.2 p hp
  have h2:=hS3.2 p hp
  exact (pairTransport3245 A P W W _ _ (initCell3370 A P 3 J p)
    ((h0.1.trans h1.1).trans h2.1) ((h0.2.trans h1.2).trans h2.2)).mp (hC0 p hp)
#print axioms widthStageStable3394
end ATG.PAResearch.L3394
