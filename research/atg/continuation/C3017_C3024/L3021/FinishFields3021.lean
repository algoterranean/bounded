import FrameExtract3021
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7

include P in
theorem frameFinishFields3021(n T x y W h s row p0 p1 c0 c1:A.α)
    (hn:leP A n T)(hh:ltP A h (A.add n (num M 2)))
    (hs:ltP A s (qSize2973 A P q))
    (hp0:leP A p0 T)(hp1:leP A p1 T)
    (f0:RowFrame3021 A P q b n T x W row h (num M 6) p0 c0)
    (f1:RowFrame3021 A P q b n T y W (sc M row) h s p1 c1):
    FinishFields3013 A P n T h row p0 p1 s W:=by
  have hs0:ltP A (num M 6) (qSize2973 A P q):=by
    rw [qSize2973,←numAdd2973 A P,show num M (66+2)=A.succ (num M 67) from numSucc2973 A P 67]
    exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by decide))
  have h5:ltP A A.zero (num M 5):=by rw [numSucc2973 A P 4];exact succ_pos A C _
  obtain ⟨hst0,hi0,hh0⟩:=frameOneHot3021 A P q b n T x W h (num M 6) row p0 c0 hs0 hh hp0 f0
  obtain ⟨hst1,hi1,hh1⟩:=frameOneHot3021 A P q b n T y W h s (sc M row) p1 c1 hs hh hp1 f1
  refine ⟨(hst0 _ hs0).mpr rfl,(hst1 _ hs).mpr rfl,(hi0 _ hh).mpr rfl,(hi1 _ hh).mpr rfl,
    (hh0 _ _ h5 hp0).mpr (Or.inl ⟨rfl,rfl⟩),(hh1 _ _ h5 hp1).mpr (Or.inl ⟨rfl,rfl⟩),?_,?_⟩
  · intro j hj hj5
    exact ⟨(hh0 _ _ hj5 (zero_le A C _)).mpr (Or.inr ⟨hj,rfl⟩),
      (hh1 _ _ hj5 (zero_le A C _)).mpr (Or.inr ⟨hj,rfl⟩)⟩
  · exact fun j p hj hj5 hp=>⟨frameBlank3021 A P q b n T x W row h (num M 6) p0 c0 j p hn hj hj5 hp f0,
      frameBlank3021 A P q b n T y W (sc M row) h s p1 c1 j p hn hj hj5 hp f1⟩

#print axioms frameFinishFields3021
end ATG.PAResearch.L2781
