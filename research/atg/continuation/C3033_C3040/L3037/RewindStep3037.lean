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
theorem rewindCore3037(n T x h row p0 p1 W F:A.α)(s1 w:Nat)
    (hn:leP A n T)(hh:leP A h (A.succ n))(hp0:leP A p0 T)(hp1:leP A p1 T)
    (hw:w<3)(hs1:s1≤67)
    (hrank:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))
    (f0:RowFrame3021 A P q b n T x W row h (num M 2) p0 A.zero)
    (f1:RowFrame3021 A P q b n T x W (sc M row) h (num M s1) p1 A.zero)
    (hread:pairAtI M W (cellAtI M q b n T row A.zero p0) (num M w))
    (hd:∀a:Nat,liveDest3029 2 a w=s1)
    (hinput:∀a:Nat,inputMoveI M h h (num M ((liveActions3029 2 a w).getD 5 0)) (sc M n))
    (hmove:∀a:Nat,moveI M p0 p1 (num M ((liveActions3029 2 a w).getD 6 0)))
    (hwrite:∀a:Nat,(liveActions3029 2 a w).getD 0 0=w):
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
  obtain ⟨hs0,hi0,hh0⟩:=frameOneHot3021 A P q b n T x W h (num M 2) row p0 A.zero (hsize 2 (by decide)) hin hp0 f0
  obtain ⟨hst1,hi1,hh1⟩:=frameOneHot3021 A P q b n T x W h (num M s1) (sc M row) p1 A.zero (hsize s1 hs1) hin hp1 f1
  have hs1':(M).bit (stateAtI M q b n T (sc M row) (num M (liveDest3029 2 a w))) W:=by
    rw [hd a];exact (hst1 _ (hsize s1 hs1)).mpr rfl
  refine liveFullStep3029 A P n T h h row p0 p1 W F 2 a w (by decide) ha hw hh hh haSym hp0 hp1 hrank
    ((hs0 _ (hsize 2 (by decide))).mpr rfl) hs1' ((hi0 _ hin).mpr rfl) ((hi1 _ hin).mpr rfl)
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

-- Actual rewind pair at nonblank cell: preserve trit and move left.
include P in
theorem rewindLeft3037(n T x h row j W F:A.α)
    (hn:leP A n T)(hh:leP A h (A.succ n))(hj:ltP A j n)(hp:leP A (A.succ j) T)
    (hrank:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))
    (f0:RowFrame3021 A P q b n T x W row h (num M 2) (A.succ j) A.zero)
    (f1:RowFrame3021 A P q b n T x W (sc M row) h (num M 2) j A.zero):
    Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F)
      (dynStep .decision (free 4) 0):=by
  obtain ⟨w,hw,hw3,hr⟩:=rewindDigit3029 A P n T x row j W hj hp
    (frameTape3021 A P q b n T x W row h _ _ _ f0)
  have hp1:leP A j T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hp
  apply rewindCore3037 A P n T x h row (A.succ j) j W F 2 w hn hh hp hp1 hw3 (by decide) hrank f0 f1 hr
  · exact fun a=>(rewindMetaNonblank3029 a w hw hw3).1
  · intro a;rw [(rewindMetaNonblank3029 a w hw hw3).2]
    exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  · intro a;rw [(rewindMetaNonblank3029 a w hw hw3).2]
    exact Or.inl ⟨rfl,Or.inr (scEq3005 A P j).symm⟩
  · intro a;rw [(rewindMetaNonblank3029 a w hw hw3).2];rfl

-- Origin blank exits rewind state2 to state3; heads/tape held.
include P in
theorem rewindExit3037(n T x h row W F:A.α)
    (hn:leP A n T)(hh:leP A h (A.succ n))
    (hrank:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))
    (f0:RowFrame3021 A P q b n T x W row h (num M 2) A.zero A.zero)
    (f1:RowFrame3021 A P q b n T x W (sc M row) h (num M 3) A.zero A.zero):
    Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F)
      (dynStep .decision (free 4) 0):=by
  have hr:=rewindOrigin3029 A P n T x row W (frameTape3021 A P q b n T x W row h _ _ _ f0)
  apply rewindCore3037 A P n T x h row A.zero A.zero W F 3 0 hn hh (zero_le A C _) (zero_le A C _) (by decide) (by decide) hrank f0 f1 hr
  · exact fun a=>(rewindMetaBlank3029 a).1
  · intro a;rw [(rewindMetaBlank3029 a).2]
    exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  · intro a;rw [(rewindMetaBlank3029 a).2]
    exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  · intro a;rw [(rewindMetaBlank3029 a).2];rfl

#print axioms rewindCore3037
#print axioms rewindLeft3037
#print axioms rewindExit3037
end ATG.PAResearch.L2781
