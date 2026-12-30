import LiveStep3029
import StableTape3029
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

include P in
theorem frameLive3037(n T x y h hnext row p0 p1 c0 c1 W F:A.α)(s a w:Nat)(hs:s<66)(ha:a<4)
    (hn:leP A n T)(hh:leP A h (A.succ n))(hhn:leP A hnext (A.succ n))
    (haSym:inputSymbolI M n h (num M a) F)(hp0:leP A p0 T)(hp1:leP A p1 T)
    (hw:w<3)
    (hrank:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))
    (f0:RowFrame3021 A P q b n T x W row h (num M s) p0 c0)
    (f1:RowFrame3021 A P q b n T y W (sc M row) hnext (num M (liveDest3029 s a w)) p1 c1)
    (hread:pairAtI M W (cellAtI M q b n T row A.zero p0) (num M w))
    (hinput:inputMoveI M h hnext (num M ((liveActions3029 s a w).getD 5 0)) (sc M n))
    (hmove:moveI M p0 p1 (num M ((liveActions3029 s a w).getD 6 0)))
    (hwrite:workUpdateI M q b n T row A.zero p0 (num M ((liveActions3029 s a w).getD 0 0)) W):
    Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F)
      (dynStep .decision (free 4) 0):=by
  have hsize(s:Nat)(hs:s≤67):ltP A (num M s) (qSize2973 A P q):=by
    rw [qSize2973,←numAdd2973 A P,show num M (66+2)=A.succ (num M 67) from numSucc2973 A P 67]
    exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ hs)
  have hin:ltP A h (A.add n (num M 2)):=by
    have hnum:num M 2=A.succ (A.succ A.zero):=by rw [numSucc2973 A P 1,numSucc2973 A P 0];rfl
    rw [hnum,(C).addS,(C).addS,(C).add0]
    exact (lt_succ_le A C _ _).mpr hh
  have hinn:ltP A hnext (A.add n (num M 2)):=by
    have hnum:num M 2=A.succ (A.succ A.zero):=by rw [numSucc2973 A P 1,numSucc2973 A P 0];rfl
    rw [hnum,(C).addS,(C).addS,(C).add0]
    exact (lt_succ_le A C _ _).mpr hhn
  have hs1:liveDest3029 s a w≤67:=(spec.legal s a w hs ha hw).1
  have hz5:ltP A A.zero (num M 5):=by rw [numSucc2973 A P 4];exact succ_pos A C _
  obtain ⟨hs0,hi0,hh0⟩:=frameOneHot3021 A P q b n T x W h (num M s) row p0 c0 (hsize s (by omega)) hin hp0 f0
  obtain ⟨hst1,hi1,hh1⟩:=frameOneHot3021 A P q b n T y W hnext (num M (liveDest3029 s a w)) (sc M row) p1 c1 (hsize _ hs1) hinn hp1 f1
  refine liveFullStep3029 A P n T h hnext row p0 p1 W F s a w hs ha hw hh hhn haSym hp0 hp1 hrank
    ((hs0 _ (hsize s (by omega))).mpr rfl) ((hst1 _ (hsize _ hs1)).mpr rfl) ((hi0 _ hin).mpr rfl) ((hi1 _ hinn).mpr rfl)
    ((hh0 _ _ hz5 hp0).mpr (Or.inl ⟨rfl,rfl⟩)) ((hh1 _ _ hz5 hp1).mpr (Or.inl ⟨rfl,rfl⟩))
    ?_ ?_ hread hinput hmove hwrite
  · intro j hj hj5
    exact ⟨(hh0 _ _ hj5 (zero_le A C _)).mpr (Or.inr ⟨hj,rfl⟩),
      (hh1 _ _ hj5 (zero_le A C _)).mpr (Or.inr ⟨hj,rfl⟩)⟩
  · exact fun j p hj hj5 hp=>⟨frameBlank3021 A P q b n T x W row h _ _ _ j p hn hj hj5 hp f0,
      frameBlank3021 A P q b n T y W (sc M row) hnext _ _ _ j p hn hj hj5 hp f1⟩
#print axioms frameLive3037
end ATG.PAResearch.L2781
