import ZeroAssignment3053
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

-- Actual end-of-input state1->state2 transition, same packed W;
-- all allocated false trits agree with the real marked zero assignment.
include P in
theorem scanEnd3053(n T row x W F:A.α)(hp:leP A (A.succ n) T)
    (hz:∀j,ltP A j n→¬(M).bit j x)
    (hrank:∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true))
    (f0:ScanFrame3053 A P n T row n (A.succ n) (oneA A) (A.succ n) W)
    (f1:RowFrame3021 A P q b n T x W (sc M row) (A.succ n) (num M 2) n A.zero):
    Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0):=by
  have hn:leP A n T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hp
  have hstate(s:Nat)(hs:s≤67):ltP A (num M s) (qSize2973 A P q):=by
    rw [qSize2973,←numAdd2973 A P,show num M (66+2)=A.succ (num M 67) from numSucc2973 A P 67]
    exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ hs)
  have hin:ltP A (A.succ n) (A.add n (num M 2)):=by
    rw [show num M 2=A.succ (A.succ A.zero) by rw [numSucc2973 A P 1,numSucc2973 A P 0];rfl,(C).addS,(C).addS,(C).add0]
    exact lt_self_succ A C _
  have hz5:ltP A A.zero (num M 5):=by rw [numSucc2973 A P 4];exact succ_pos A C _
  have h1:num M 1=oneA A:=zero_add A C _
  have hst0:ltP A (oneA A) (qSize2973 A P q):=h1 ▸ hstate 1 (by decide)
  obtain ⟨hs0,hi0,hh0⟩:=scanFrameOneHot3053 A P n T W _ _ row _ n hst0 hin hp f0
  obtain ⟨hst1,hi1,hh1⟩:=frameOneHot3021 A P q b n T x W _ _ (sc M row) _ A.zero (hstate 2 (by decide)) hin hn f1
  have hread:=initReadBlank3045 A P n T row n W hp (scanFrameTape3053 A P n T row n _ _ _ W f0)
  have hwrite:=initStableBlank3053 A P n T row n (A.succ n) W
    (fun h=>lt_not_le A C _ _ (lt_self_succ A C _) h.2)
    (scanFrameTape3053 A P n T row n _ _ _ W f0)
    (fullScanFromLinked3053 A P n T (sc M row) x W hz (frameTape3021 A P q b n T x W (sc M row) _ _ _ _ f1))
  refine liveFullStep3029 A P n T (A.succ n) (A.succ n) row (A.succ n) n W F 1 3 0
    (by decide) (by decide) (by decide) (le_refl A C _) (le_refl A C _)
    (Or.inr (Or.inl ⟨(scEq3005 A P n).symm,rfl⟩)) hp hn hrank ?_ ?_
    ((hi0 _ hin).mpr rfl) ((hi1 _ hin).mpr rfl)
    ((hh0 _ _ hz5 hp).mpr (Or.inl ⟨rfl,rfl⟩)) ((hh1 _ _ hz5 hn).mpr (Or.inl ⟨rfl,rfl⟩))
    ?_ ?_ hread ?_ ?_ hwrite
  · rw [h1];exact (hs0 _ hst0).mpr rfl
  · change (M).bit (stateAtI M q b n T (sc M row) (num M 2)) W
    exact (hst1 _ (hstate 2 (by decide))).mpr rfl
  · exact fun l hl hl5=>⟨(hh0 _ _ hl5 (zero_le A C _)).mpr (Or.inr ⟨hl,rfl⟩),
      (hh1 _ _ hl5 (zero_le A C _)).mpr (Or.inr ⟨hl,rfl⟩)⟩
  · exact fun l u hl hl5 hu=>⟨scanFrameBlank3053 A P n T row n _ _ _ W l u hn hl hl5 hu f0,
      frameBlank3021 A P q b n T x W (sc M row) _ _ _ _ l u hn hl hl5 hu f1⟩
  · exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  · exact Or.inl ⟨rfl,Or.inr (scEq3005 A P n).symm⟩

#print axioms scanEnd3053
end ATG.PAResearch.L2781
