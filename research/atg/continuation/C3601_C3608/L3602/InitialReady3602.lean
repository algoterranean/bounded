import PaidRoster3594
import WidthStable3394
import CandidateFromBlank3402
namespace ATG.PAResearch.L3394
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3362 ATG.PAResearch.L3378 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3269 ATG.PAResearch.L3245
open ATG.PAResearch.L3530
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 0

-- Combining exact all-model state coverage with the literal untouched
-- tape induction. Stage4's [2,1,2] cap survives the entire actual
-- measurement+rewind from blank through consume_start.
include P in
theorem flagFromBlank3602(raw:List Bool)(q b:Nat)(hq:8<q)(n T W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTime:ltP A (A.add (A.succ (A.add (num M 4) n)) n) T)
    (hSize:leP A (A.succ n) T)
    (hInit:InitCert3370 raw q b)(hEntry:StdEntry3378 raw q b)(hMeasure:StdMeasure3378 raw q b)
    (hBack:StdLenBack3386 raw q b)(hStay:StdLenBackInput3394 raw q b)
    (hFlag3:StdFlagQuiet3530 raw q b 3)(hFlag4:StdFlagQuiet3530 raw q b 4)
    (hFlag6:StdFlagQuiet3530 raw q b 6):
    FlagZero3530 A P (num M q) (num M b) n T (A.succ (A.add (A.succ (A.add (num M 4) n)) n)) W A.zero:=by
  let q':=num M q
  let b':=num M b
  let e:=embedWord2973 A raw
  let r0:=num M 3
  let r1:=num M 4
  let r2:=A.succ (A.add r1 n)
  let r3:=A.succ (A.add r2 n)
  let s:=A.succ n
  let h:=A.zero
  have hr3:leP A r3 T:=(succ_le_lt A C _ _).mpr hTime
  have hr2:leP A r2 T:=le_trans A C _ _ _ (add_ge_left A r2 n)
     (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hr3)
  have hr1:leP A r1 T:=le_trans A C _ _ _ (add_ge_left A r1 n)
     (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hr2)
  have hr0:ltP A r0 T:=lt_le_trans A C _ _ _ (numLt3362 A P 3 4 (by decide)) hr1
  have ho:leP A h T:=zero_le A C _
  have hFrame:=initReach3370 A P raw q b (by omega) n T W F hTrace (lt_le A _ _ hr0) hInit
  obtain ⟨_,hH0,hC0⟩:=hFrame.2.2 J (tapeLt3370 A P 0 (by decide))
  have hFlag0:FlagZero3530 A P q' b' n T r0 W h:=by
    refine ⟨?_,?_⟩
    · simpa [initHead3370,h,numEq3370 A P] using hH0
    · have hc:=hC0 A.zero ho
      have h04:num M 0≠num M 4:=fun he=>(by decide : (0:Nat)≠4) ((numEq3370 A P 0 4).mp he)
      unfold initCell3370 at hc
      rw [if_neg h04] at hc
      exact hc
  have hFlag1:=flagQuietRow3530 A P raw q b 3 (by omega) n T r0 W F h hTrace hr0 ho hFrame.1 hFlag0 hFlag3
  have hr01:sc M r0=r1:=scNum3370 A P 3
  rw [hr01] at hFlag1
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
  have hS2:=flagQuietSegment3530 A P raw q b 4 (by omega) n T r1 s W F h hTrace (by rw [hr12];exact hr2) ho hFState hFlag1 hFlag4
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
  have hS3:=flagQuietSegment3530 A P raw q b 6 (by omega) n T r2 s W F h hTrace (by rw [hr23];exact hr3) ho hBState hS2 hFlag6
  rw [hr23] at hS3
  exact hS3
#print axioms flagFromBlank3602
end ATG.PAResearch.L3394

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3410 ATG.PAResearch.L3506
open ATG.PAResearch.L3434 ATG.PAResearch.L3514 ATG.PAResearch.L3402 ATG.PAResearch.L3386 ATG.PAResearch.L3394 ATG.PAResearch.L3498 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3378 ATG.PAResearch.L3321
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 7000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M

include P in
theorem readyFromBlank3602(raw:List Bool)(q b:Nat)(hq:8<q)(n T W F:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hTime:ltP A (A.add (A.succ (A.add (N 4) n)) n) T)
 (hSize:leP A (A.succ n) T)
 (hInit:InitCert3370 raw q b)(hEntry:StdEntry3378 raw q b)(hMeasure:StdMeasure3378 raw q b)
 (hBack:StdLenBack3386 raw q b)(hStay:StdLenBackInput3394 raw q b)
 (hStage3:StdStageUntouched3394 raw q b 3)(hStage4:StdStageUntouched3394 raw q b 4)
 (hStage6:StdStageUntouched3394 raw q b 6)
 (hCand3:StdCandidateWidth3402 raw q b 3)(hCand4:StdCandidateWidth3402 raw q b 4)(hCand6:StdCandidateWidth3402 raw q b 6)
 (hFlag3:StdFlagQuiet3530 raw q b 3)(hFlag4:StdFlagQuiet3530 raw q b 4)(hFlag6:StdFlagQuiet3530 raw q b 6):
 Ready3594 A P (N q) (N b) n T (A.succ (A.add (A.succ (A.add (N 4) n)) n)) W
    (A.succ A.zero) A.zero (sc M n) A.zero (A.succ A.zero) (A.succ A.zero):=by
 let row:=A.succ (A.add (A.succ (A.add (N 4) n)) n)
 have hRow:leP A row T:=(succ_le_lt A C _ _).mpr hTime
 have h2T:leP A (N 2) T:=le_trans A C _ _ _ (numMono2965 A P 2 4 (by decide))
   (le_trans A C _ _ _ (add_ge_left A _ _) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _))
     (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hTime))))
 have h1T:leP A (N 1) T:=le_trans A C _ _ _ (numMono2965 A P 1 2 (by decide)) h2T
 have hOne:N 1=A.succ A.zero:=numSucc2973 A P 0
 have hSC0:sc M A.zero=N 1:=by rw [scEq3005 A P];exact hOne.symm
 have hSC1:sc M (A.succ A.zero)=N 2:=by rw [←hOne,scNum3370 A P 1]
 have hWone:(M).one=N 1:=oneNum3370 A P
 obtain ⟨hState,hInput,hWH,hMeasured,hCapHead,hCapCells⟩:=widthStageStable3394 A P raw q b hq n T W F hTrace hTime hSize hInit hEntry hMeasure hBack hStay hStage3 hStage4 hStage6
 obtain ⟨hCandHead,hCandCells⟩:=candidateFromBlank3402 A P raw q b hq n T W F hTrace hTime hSize hInit hEntry hMeasure hBack hStay hCand3 hCand4 hCand6
 have hFlag:=flagFromBlank3602 A P raw q b hq n T W F hTrace hTime hSize hInit hEntry hMeasure hBack hStay hFlag3 hFlag4 hFlag6
 have hCandidate:Candidate3498 A P (A.succ A.zero) A.zero:=by
   have he:embedWord2973 A [true]=A.succ A.zero:=by
     simp only [embedWord2973,if_true,prependBit,(C).mul0,zero_add A C,oneA]
   unfold Candidate3498
   have hl:(M).length (embedWord2973 A [true])=A.succ A.zero:=by
     simpa only [List.nil_append,List.length_nil,Nat.zero_add,numSucc2973 A P 0] using embedMarkedLength2973 A P []
   rwa [he] at hl
 have hBase:CapEcho3522 A P (N q) (N b) n T row row W (N 8) (sc M n) (sc M (A.succ A.zero)):=
   ⟨hState,by rwa [scEq3005 A P],by rwa [hSC1],fun _ _=>⟨Iff.rfl,Iff.rfl⟩⟩
 have hCap:CapTape3522 A P (N q) (N b) n T row W (A.succ A.zero) (A.succ A.zero):=by
   refine ⟨?_,?_,?_⟩
   · simpa [initCell3370,numEq3370 A P,show N 0=A.zero from rfl] using hCapCells A.zero (zero_le A C _)
   · rw [hSC1]
     simpa [initCell3370,numEq3370 A P] using hCapCells (N 2) h2T
   · intro p hp hpt
     have he:p=A.succ A.zero:=le_antisymm A C _ _ hpt ((succ_le_lt A C _ _).mpr hp)
     subst p
     rw [←hOne]
     refine ⟨fun _=>?_,fun h=>False.elim (lt_irrefl A C _ h)⟩
     simpa [initCell3370,numEq3370 A P] using hCapCells (N 1) h1T
 have hTape:WitnessTape3434 A P (N q) (N b) n T row W (A.succ A.zero) A.zero:=by
   refine ⟨?_,?_,fun p hp=>False.elim (not_lt_zero A C _ hp)⟩
   · simpa [candidateCell3402] using hCandCells A.zero (zero_le A C _)
   · rw [hSC0]
     simpa [candidateCell3402,hWone] using hCandCells (N 1) h1T
 have hBlank:BlankTail3514 A P (N q) (N b) n T row W A.zero:=by
   intro p hp hpt
   have hn:p≠A.zero:=fun he=>not_lt_zero A C _ (he ▸ hp)
   have hm:p≠(M).one:=by
     intro he
     rw [he,hSC0,hWone] at hp
     exact lt_irrefl A C _ hp
   simpa [candidateCell3402,hn,hm,show N 0=A.zero from rfl] using hCandCells p hpt
 refine ⟨hRow,zero_le A C _,le_refl A C _,le_refl A C _,hCandidate,hBase,?_,hWH,hFlag,hCap,hTape,hBlank,hMeasured⟩
 rwa [hSC0,←hWone]
#print axioms readyFromBlank3602
end ATG.PAResearch.L3554
