import AnyRow3013
import PhysicalTable3005
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957 ATG.PaperII.NativeStateSix2949
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode PaperI.TransitionProof PaperI.DynamicProof
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem liveScanNumeral3029(s a w:Nat):
    scanRowI M (num M s) (num M a) (num M w) A.zero A.zero A.zero A.zero=
      num M (anyIndex3013 s a w):=by
  change scanRowI M (num M s) (num M a) (num M w) (num M 0) (num M 0) (num M 0) (num M 0)=_
  unfold scanRowI
  change A.add (A.mul (num M s) (num M 972))
    (A.add (A.mul (num M 3) (A.add (A.mul (num M 3)
     (A.add (A.mul (num M 3) (A.add (A.mul (num M 3) (A.add (A.mul (num M 3) (num M a)) (num M w))) (num M 0))) (num M 0))) (num M 0))) (num M 0))=_
  simp only [←numMul2981 A P,←numAdd2973 A P]
  congr 1
  unfold anyIndex3013
  omega

-- Exact literal action metadata read by the historical native serializer.
def liveActions3029(s a w:Nat):List Nat:=
  (ATG.PaperII.PCMDecisionCounter.row spec s a w).actions

def liveDest3029(s a w:Nat):Nat:=
  (ATG.PaperII.PCMDecisionCounter.row spec s a w).dest

include P in
theorem liveAction3029(s a w j:Nat)(hs:s<66)(ha:a<4)(hw:w<3)(hj:j<11):
    pairAtI M (embedWord2973 A nativeWord)
      (actionAtI M (num M 66) (num M 7) (num M (anyIndex3013 s a w)) (num M j))
      (num M ((liveActions3029 s a w).getD j 0)):=by
  have hf: j<fields .decision:=hj
  have hp:PairAt nativeWord (actionN .decision nativeCode.q (width nativeCode.q) (anyIndex3013 s a w) j)
      ((liveActions3029 s a w).getD j 0):=by
    apply (parsed_action_pair native_parses (anyRowBound3013 s a w hs ha hw) hf).mpr
    rw [anyRowExact3013 s a w hs ha hw]
    rfl
  rw [reservedQ2989,width66_2989] at hp
  rw [actionNumeral3005 A P]
  exact embedPair3005 A P _ _ _ hp

-- Real destination rank comparison, with variable packed W and its
-- physically retained header. Internal bit index j can be nonstandard
-- as a parameter but the actual bound j<7 forces one of the 7 numerals.
include P in
theorem liveDestination3029(s a w:Nat)(hs:s<66)(ha:a<4)(hw:w<3)(W:A.α)
    (hrank:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true)):
    ∀j,leP A j (num M 7)→ltI M j (num M 7)→
      ((M).bit (A.add (codeRowI M (num M 66) (num M 7) (num M (anyIndex3013 s a w))) j)
        (embedWord2973 A nativeWord)↔(M).bit (A.add (A.mul (num M (liveDest3029 s a w)) (num M 7)) j) W):=by
  intro j hj hlt
  obtain ⟨k,hk,rfl⟩:=finiteIndex2973 A P j 7 hj
  have hk':k<7:=Nat.lt_of_le_of_ne hk (fun he=>hlt.2 (congrArg (num M) he))
  have hd:∀t<width nativeCode.q,bitAt nativeWord
      (codeRowN .decision nativeCode.q (width nativeCode.q) (anyIndex3013 s a w)+t)↔
      bitAt nativeRankMarked2981 (liveDest3029 s a w*width nativeCode.q+t):=by
    apply (parsed_dest_bits native_parses (anyRowBound3013 s a w hs ha hw) (rankRows_ok _) nativeRankMarkedPrefix2981 (by rw [reservedQ2989];exact (spec.legal s a w hs ha hw).1)).mpr
    rw [anyRowExact3013 s a w hs ha hw]
    rfl
  rw [reservedQ2989,width66_2989] at hd
  rw [codeRowNumeral3005 A P,←numMul2981 A P,←numAdd2973 A P,←numAdd2973 A P]
  exact (embedWordBit2973 A P _ _).trans ((hd k hk').trans (hrank _ (by have h:(liveDest3029 s a w)≤67:=(spec.legal s a w hs ha hw).1;omega)).symm)

#print axioms liveScanNumeral3029
#print axioms liveAction3029
#print axioms liveDestination3029
end ATG.PAResearch.L2781
