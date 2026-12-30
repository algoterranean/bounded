import LiveStep3029
import RewindMeta3029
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

-- Generic real row pair extraction: state, input and heads both rows,
-- with all four inactive tapes blank. Unlike FinishFields, first state
-- need not be 6.
include P in
theorem rewindAnyCore3077(n T x h row p0 p1 W F:A.α)(s0 s1 w:Nat)(hs0:s0<66)
    (hn:leP A n T)(hh:leP A h (A.succ n))(hp0:leP A p0 T)(hp1:leP A p1 T)
    (hw:w<3)(hs1:s1≤67)
    (hrank:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))
    (f0:RowFrame3021 A P q b n T x W row h (num M s0) p0 A.zero)
    (f1:RowFrame3021 A P q b n T x W (sc M row) h (num M s1) p1 A.zero)
    (hread:pairAtI M W (cellAtI M q b n T row A.zero p0) (num M w))
    (hd:∀a:Nat,liveDest3029 s0 a w=s1)
    (hinput:∀a:Nat,inputMoveI M h h (num M ((liveActions3029 s0 a w).getD 5 0)) (sc M n))
    (hmove:∀a:Nat,moveI M p0 p1 (num M ((liveActions3029 s0 a w).getD 6 0)))
    (hwrite:∀a:Nat,(liveActions3029 s0 a w).getD 0 0=w):
    Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F)
      (dynStep .decision (free 4) 0):=by
  obtain ⟨a,ha,haSym⟩:=inputActual3005 A P n h F hh
  have hsize(s:Nat)(hs:s≤67):ltP A (num M s) (qSize2973 A P q):=by
    rw [qSize2973,←numAdd2973 A P,show num M (66+2)=A.succ (num M 67) from numSucc2973 A P 67]
    exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ hs)
  have hin:ltP A h (A.add n (num M 2)):=by
    have hnum:num M 2=A.succ (A.succ A.zero):=by rw [numSucc2973 A P 1,numSucc2973 A P 0];rfl
    rw [hnum,(C).addS,(C).addS,(C).add0]
    exact (lt_succ_le A C _ _).mpr hh
  have hz5:ltP A A.zero (num M 5):=by rw [numSucc2973 A P 4];exact succ_pos A C _
  obtain ⟨hst0,hi0,hh0⟩:=frameOneHot3021 A P q b n T x W h (num M s0) row p0 A.zero (hsize s0 (by omega)) hin hp0 f0
  obtain ⟨hst1,hi1,hh1⟩:=frameOneHot3021 A P q b n T x W h (num M s1) (sc M row) p1 A.zero (hsize s1 hs1) hin hp1 f1
  have hs1':(M).bit (stateAtI M q b n T (sc M row) (num M (liveDest3029 s0 a w))) W:=by
    rw [hd a];exact (hst1 _ (hsize s1 hs1)).mpr rfl
  refine liveFullStep3029 A P n T h h row p0 p1 W F s0 a w hs0 ha hw hh hh haSym hp0 hp1 hrank
    ((hst0 _ (hsize s0 (by omega))).mpr rfl) hs1' ((hi0 _ hin).mpr rfl) ((hi1 _ hin).mpr rfl)
    ((hh0 _ _ hz5 hp0).mpr (Or.inl ⟨rfl,rfl⟩)) ((hh1 _ _ hz5 hp1).mpr (Or.inl ⟨rfl,rfl⟩))
    ?_ ?_ hread (hinput a) (hmove a) ?_
  · intro j hj hj5
    exact ⟨(hh0 _ _ hj5 (zero_le A C _)).mpr (Or.inr ⟨hj,rfl⟩),
      (hh1 _ _ hj5 (zero_le A C _)).mpr (Or.inr ⟨hj,rfl⟩)⟩
  · exact fun j p hj hj5 hp=>⟨frameBlank3021 A P q b n T x W row h _ _ _ j p hn hj hj5 hp f0,
      frameBlank3021 A P q b n T x W (sc M row) h _ _ _ j p hn hj hj5 hp f1⟩
  · rw [hwrite a]
    exact stableTapeWrite3029 A P n T x row A.zero p0 W _ hp0
      (frameTape3021 A P q b n T x W row h _ _ _ f0)
      (frameTape3021 A P q b n T x W (sc M row) h _ _ _ f1) hread


#print axioms rewindAnyCore3077
end ATG.PAResearch.L2781
