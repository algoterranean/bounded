import CandidateStable3402
import WidthCoverage3394
namespace ATG.PAResearch.L3402
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3362 ATG.PAResearch.L3378 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3394
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2
noncomputable section
open Classical
noncomputable def candidateCell3402(p:A.α):A.α:=if p=A.zero∨p=(M).one then num M 2 else A.zero

include P in
theorem candidateFromBlank3402(raw:List Bool)(q b:Nat)(hq:8<q)(n T W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTime:ltP A (A.add (A.succ (A.add (num M 4) n)) n) T)
    (hSize:leP A (A.succ n) T)
    (hInit:InitCert3370 raw q b)(hEntry:StdEntry3378 raw q b)(hMeasure:StdMeasure3378 raw q b)
    (hBack:StdLenBack3386 raw q b)(hStay:StdLenBackInput3394 raw q b)
    (hCand3:StdCandidateWidth3402 raw q b 3)(hCand4:StdCandidateWidth3402 raw q b 4)
    (hCand6:StdCandidateWidth3402 raw q b 6):
    let row:=A.succ (A.add (A.succ (A.add (num M 4) n)) n)
    let q':=num M q
    let b':=num M b
    (M).bit (headAtI M q' b' n T row J (M).one) W∧
    ∀p,leP A p T→pairAtI M W (cellAtI M q' b' n T row J p) (candidateCell3402 A P p):=by
  classical
  let q':=num M q;let b':=num M b;let e:=embedWord2973 A raw
  let r0:=num M 3;let r1:=num M 4
  let rEnd:=A.add r1 n;let r2:=A.succ rEnd;let r3:=A.succ (A.add r2 n)
  let s:=A.succ n
  have hr3:leP A r3 T:=(succ_le_lt A C _ _).mpr hTime
  have hr2:leP A r2 T:=le_trans A C _ _ _ (add_ge_left A r2 n)
     (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hr3)
  have hr1:leP A r1 T:=le_trans A C _ _ _ (add_ge_left A r1 n)
     (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hr2)
  have hr0:ltP A r0 T:=lt_le_trans A C _ _ _ (numLt3362 A P 3 4 (by decide)) hr1
  have ho:leP A (M).one T:=by
    rw [oneNum3370 A P];exact le_trans A C _ _ _ (numMono2965 A P 1 4 (by decide)) hr1
  have hFrame:=initReach3370 A P raw q b (by omega) n T W F hTrace (lt_le A _ _ hr0) hInit
  obtain ⟨_,hH0,hC0⟩:=hFrame.2.2 J (tapeLt3370 A P 2 (by decide))
  have hH0':(M).bit (headAtI M q' b' n T r0 J A.zero) W:=by
    simpa [initHead3370,numEq3370 A P] using hH0
  have hC0'(p:A.α)(hp:leP A p T):pairAtI M W (cellAtI M q' b' n T r0 J p) A.zero:=by
    simpa [initCell3370,numEq3370 A P] using hC0 p hp
  obtain ⟨hH1,_,hWrite1,hK1⟩:=candidateWidthStep3402 A P raw q b 3 (by omega) n T r0 A.zero A.zero W F A.zero
    hTrace hr0 (zero_le A C _) (zero_le A C _) hFrame.1 hFrame.2.1 hH0' (hC0' A.zero (zero_le A C _)) hCand3
  simp at hH1 hWrite1
  rw [show sc M A.zero=(M).one from zero_add A C _,scNum3370 A P 3] at hH1
  rw [scNum3370 A P 3] at hWrite1 hK1
  have hC1(p:A.α)(hp:leP A p T):pairAtI M W (cellAtI M q' b' n T r1 J p) (if p=A.zero then num M 2 else A.zero):=by
    by_cases he:p=A.zero
    · subst p;simp only [if_true];exact hWrite1
    · simp only [he,if_false]
      have hh:=hK1 p hp he
      exact (pairTransport3245 A P W W _ _ A.zero hh.1 hh.2).mp (hC0' p hp)
  obtain ⟨hs,hi,hh,hw⟩:=entryMeasure3378 A P raw q b (by omega) n T W F hTrace hr0 (lt_le A _ _ hr0) hInit hEntry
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
#print axioms candidateFromBlank3402
end
end ATG.PAResearch.L3402
