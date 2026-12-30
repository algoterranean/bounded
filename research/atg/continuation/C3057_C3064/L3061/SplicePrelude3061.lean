import SpliceFrame3045
import InitScanGrid3053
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

-- Actual PA word splice at physical row boundary. Entire rank header
-- preserved from W0; every old/tail row's frame retained on its side.
include P in
theorem splicePrelude3061(n T R W0 W1:A.α)
    (hrank0:∀j:Nat,j<476→((M).bit (num M j) W0↔nativeRankMarked2981.getD j false=true)):
    ∃W,(M).length W=A.succ (A.add (rankSize2965 A P q b)
      (A.mul (A.succ T) (width2965 A P q n T)))∧
      Eval M (fun i=>num M (nativeStaticNums2981 i))
        (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))∧
      (∀i j h s head,leP A i T→ltP A i R→
        ScanFrame3053 A P n T i j h s head W0→ScanFrame3053 A P n T i j h s head W)∧
      (∀i x h s head cursor,leP A i T→ltP A i R→
        RowFrame3021 A P q b n T x W0 i h s head cursor→RowFrame3021 A P q b n T x W i h s head cursor)∧
      (∀i x h s head cursor,leP A i T→leP A R i→
        RowFrame3021 A P q b n T x W1 i h s head cursor→RowFrame3021 A P q b n T x W i h s head cursor):=by
  let base:=rankSize2965 A P q b
  let width:=width2965 A P q n T
  let cut:=A.add base (A.mul R width)
  let N:=A.add base (A.mul (A.succ T) width)
  obtain ⟨W,hlen,hbits⟩:=bitSplice3037 A P cut W0 W1 N
  have hbase:base=num M 476:=rankAreaI2997 A P
  have hg:leP A base N:=add_ge_left A _ _
  have hc:leP A base cut:=add_ge_left A _ _
  have hlen':leP A (num M 476) ((M).length W):=by
    rw [hlen,←hbase]
    exact le_trans A C _ _ _ hg (lt_le A _ _ (lt_self_succ A C _))
  have hbit:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true):=by
    intro j hj
    have hj':ltP A (num M j) base:=by
      rw [hbase,show num M 476=A.succ (num M 475) from numSucc2973 A P 475]
      exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
    have hcut:ltP A (num M j) cut:=lt_le_trans A C _ _ _ hj' hc
    have hN:ltP A (num M j) N:=lt_le_trans A C _ _ _ hj' hg
    exact (hbits _ hN).trans ((show _↔(M).bit (num M j) W0 by
      simp only [hcut,true_and,show ¬leP A cut (num M j) from fun he=>lt_not_le A C _ _ hcut he,false_and,or_false]).trans (hrank0 j hj))
  refine ⟨W,hlen,staticInPackedW2989 A P W hlen' hbit,hbit,?_,?_,?_⟩
  · intro i j h s head hi hR f off hoff
    let a:=rowAddr2965 A base width i off
    have hcut:ltP A a cut:=rowAddrBound2965 A P base width R i off hR hoff
    have hN:ltP A a N:=rowAddrBound2965 A P base width (A.succ T) i off ((lt_succ_le A C _ _).mpr hi) hoff
    exact (hbits a hN).trans ((show _↔(M).bit a W0 by
      simp only [hcut,true_and,show ¬leP A cut a from fun he=>lt_not_le A C _ _ hcut he,false_and,or_false]).trans (f off hoff))
  · intro i x h s head cursor hi hR f off hoff
    let a:=rowAddr2965 A base width i off
    have hcut:ltP A a cut:=rowAddrBound2965 A P base width R i off hR hoff
    have hN:ltP A a N:=rowAddrBound2965 A P base width (A.succ T) i off ((lt_succ_le A C _ _).mpr hi) hoff
    exact (hbits a hN).trans ((show _↔(M).bit a W0 by
      simp only [hcut,true_and,show ¬leP A cut a from fun he=>lt_not_le A C _ _ hcut he,false_and,or_false]).trans (f off hoff))
  · intro i x h s head cursor hi hR f off hoff
    let a:=rowAddr2965 A base width i off
    have hcut:leP A cut a:=rowAfterBound3045 A P base width i R off hR
    have hN:ltP A a N:=rowAddrBound2965 A P base width (A.succ T) i off ((lt_succ_le A C _ _).mpr hi) hoff
    exact (hbits a hN).trans ((show _↔(M).bit a W1 by
      simp only [hcut,true_and,show ¬ltP A a cut from fun he=>lt_not_le A C _ _ he hcut,false_and,false_or]).trans (f off hoff))

#print axioms splicePrelude3061
end ATG.PAResearch.L2781
