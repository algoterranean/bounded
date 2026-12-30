import InitLocal3053
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

-- Actual allocation transition directly from physical frames.
include P in
theorem initDataFrame3053(n T row j W F:A.α)(hj:ltP A j n)
    (hp:leP A (A.succ (A.succ j)) T)
    (hrank:∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true))
    (f0:ScanFrame3053 A P n T row j (A.succ j) (oneA A) (A.succ j) W)
    (f1:ScanFrame3053 A P n T (sc M row) (A.succ j) (A.succ (A.succ j)) (oneA A) (A.succ (A.succ j)) W):
    Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0):=by
  have hpn:leP A (A.succ j) n:=(succ_le_lt A C _ _).mpr hj
  have hnext:leP A (A.succ (A.succ j)) (A.succ n):=by
    obtain ⟨u,hu⟩:=hpn;exact ⟨u,by rw [succ_add A C,hu]⟩
  have hh:leP A (A.succ j) (A.succ n):=le_trans A C _ _ _ hpn (lt_le A _ _ (lt_self_succ A C _))
  have hp0:leP A (A.succ j) T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hp
  have hpj:leP A j T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hp0
  have hstate:ltP A (oneA A) (qSize2973 A P q):=by
    rw [←show num M 1=oneA A from zero_add A C _,qSize2973,←numAdd2973 A P,show num M (66+2)=A.succ (num M 67) from numSucc2973 A P 67]
    exact (lt_succ_le A C _ _).mpr (numMono2965 A P 1 67 (by decide))
  have hin(z:A.α)(hz:leP A z (A.succ n)):ltP A z (A.add n (num M 2)):=by
    have hnum:num M 2=A.succ (A.succ A.zero):=by rw [numSucc2973 A P 1,numSucc2973 A P 0];rfl
    rw [hnum,(C).addS,(C).addS,(C).add0]
    exact (lt_succ_le A C _ _).mpr hz
  have hz5:ltP A A.zero (num M 5):=by rw [numSucc2973 A P 4];exact succ_pos A C _
  obtain ⟨hs0,hi0,hh0⟩:=scanFrameOneHot3053 A P n T W _ _ row _ j hstate (hin _ hh) hp0 f0
  obtain ⟨hs1,hi1,hh1⟩:=scanFrameOneHot3053 A P n T W _ _ (sc M row) _ (A.succ j) hstate (hin _ hnext) hp f1
  have h1:num M 1=oneA A:=zero_add A C _
  refine initScanStep3045 A P n T row j W F hj hp hrank ?_ ?_
    ((hi0 _ (hin _ hh)).mpr rfl) ((hi1 _ (hin _ hnext)).mpr rfl)
    ((hh0 _ _ hz5 hp0).mpr (Or.inl ⟨rfl,rfl⟩)) ((hh1 _ _ hz5 hp).mpr (Or.inl ⟨rfl,rfl⟩))
    ?_ ?_ (scanFrameTape3053 A P n T row j _ _ _ W f0) (scanFrameTape3053 A P n T (sc M row) (A.succ j) _ _ _ W f1)
  · rw [h1];exact (hs0 _ hstate).mpr rfl
  · rw [h1];exact (hs1 _ hstate).mpr rfl
  · exact fun l hl hl5=>⟨(hh0 _ _ hl5 (zero_le A C _)).mpr (Or.inr ⟨hl,rfl⟩),
      (hh1 _ _ hl5 (zero_le A C _)).mpr (Or.inr ⟨hl,rfl⟩)⟩
  · exact fun l u hl hl5 hu=>⟨scanFrameBlank3053 A P n T row j _ _ _ W l u hpj hl hl5 hu f0,
      scanFrameBlank3053 A P n T (sc M row) (A.succ j) _ _ _ W l u hp0 hl hl5 hu f1⟩

-- Single actual W, initial dynInitial, dynStep row0 and all n allocated
-- cells scanned in state1 before the end-of-input marker.
include P in
theorem initRun3053(n T F:A.α)(hT:leP A (A.succ n) T):
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i))
        (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M codeW W F) (dynInitial .decision 0)∧
      Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
      (∀j,ltP A j n→Eval M (stepEnvI M q b n T (A.succ j) A.zero) (stringsI M codeW W F)
        (dynStep .decision (free 4) 0))∧
      ScanFrame3053 A P n T (A.succ n) n (A.succ n) (oneA A) (A.succ n) W:=by
  obtain ⟨W,_,hstatic,hrank,hinit,f0,hframes⟩:=initScanGrid3053 A P n T F
  have hp:leP A (oneA A) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr (succ_pos A C n)) hT
  have f1:ScanFrame3053 A P n T (sc M A.zero) A.zero (oneA A) (oneA A) (oneA A) W:=by
    rw [scEq3005 A P];exact hframes A.zero (zero_le A C _) hp
  refine ⟨W,hstatic,hinit,initStart3053 A P n T W F hp hrank f0 f1,?_,hframes n (le_refl A C _) hT⟩
  intro j hj
  have hj':leP A (A.succ j) n:=(succ_le_lt A C _ _).mpr hj
  have hp2:leP A (A.succ (A.succ j)) T:=by
    apply le_trans A C _ _ _ _ hT
    obtain ⟨u,hu⟩:=hj'
    exact ⟨u,by rw [succ_add A C,hu]⟩
  have hp1:leP A (A.succ j) T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hp2
  have f0:=hframes j (lt_le A _ _ hj) hp1
  have f1:=hframes (A.succ j) hj' hp2
  have f1':ScanFrame3053 A P n T (sc M (A.succ j)) (A.succ j) (A.succ (A.succ j)) (oneA A) (A.succ (A.succ j)) W:=by
    rw [scEq3005 A P];exact f1
  exact initDataFrame3053 A P n T (A.succ j) j W F hj hp2 hrank f0 f1'

#print axioms initDataFrame3053
#print axioms initRun3053
end ATG.PAResearch.L2781
