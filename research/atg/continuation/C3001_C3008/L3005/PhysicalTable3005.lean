import RowProjection3005
import RankRetained3005
import PaperITransitionProof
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
theorem carryScanNumeral3005(a:Nat):
    scanRowI M (num M 6) (num M a) (num M 2) A.zero A.zero A.zero A.zero=
      num M (carryIndex3005 a):=by
  change scanRowI M (num M 6) (num M a) (num M 2) (num M 0) (num M 0) (num M 0) (num M 0)=_
  unfold scanRowI
  change A.add (A.mul (num M 6) (num M 972))
    (A.add (A.mul (num M 3) (A.add (A.mul (num M 3)
     (A.add (A.mul (num M 3) (A.add (A.mul (num M 3) (A.add (A.mul (num M 3) (num M a)) (num M 2))) (num M 0))) (num M 0))) (num M 0))) (num M 0))=_
  simp only [←numMul2981 A P,←numAdd2973 A P]
  congr 1
  unfold carryIndex3005
  omega

include P in
theorem codeRowNumeral3005(r:Nat):
    codeRowI M (num M 66) (num M 7) (num M r)=num M (codeRowN .decision 66 7 r):=by
  unfold codeRowI sc codeRowN
  change A.add (A.add (num M 66) (oneA A)) (A.mul (num M r) (A.add (num M 7) (num M 22)))=_
  rw [←show num M 1=oneA A from zero_add A C _]
  simp only [←numAdd2973 A P,←numMul2981 A P]
  rfl

include P in
theorem actionNumeral3005(r j:Nat):
    actionAtI M (num M 66) (num M 7) (num M r) (num M j)=num M (actionN .decision 66 7 r j):=by
  unfold actionAtI actionN
  rw [codeRowNumeral3005 A P]
  change A.add (num M (codeRowN .decision 66 7 r)) (A.add (num M 7) (A.mul (num M 2) (num M j)))=_
  simp only [←numAdd2973 A P,←numMul2981 A P]

include P in
theorem embedPair3005(w:Bits)(i v:Nat)(h:PairAt w i v):
    pairAtI M (embedWord2973 A w) (num M i) (num M v):=by
  have hb:=embedWordBit2973 A P w i
  have hb':(M).bit (sc M (num M i)) (embedWord2973 A w)↔bitAt w (i+1):=by
    rw [show sc M (num M i)=num M (i+1) from rfl]
    exact embedWordBit2973 A P w _
  rcases h with ⟨rfl,h0,h1⟩|⟨rfl,h0,h1⟩|⟨rfl,h0,h1⟩
  · exact Or.inl ⟨rfl,fun h=>h0 (hb.mp h),fun h=>h1 (hb'.mp h)⟩
  · exact Or.inr (Or.inl ⟨zero_add A C _,fun h=>h0 (hb.mp h),hb'.mpr h1⟩)
  · exact Or.inr (Or.inr ⟨rfl,hb.mpr h0,fun h=>h1 (hb'.mp h)⟩)

-- Real selected action trits, not a separately stipulated abstract
-- state table. All four scanned input symbols and 11 columns.
include P in
theorem carryAction3005(a j:Nat)(ha:a<4)(hj:j<11):
    pairAtI M (embedWord2973 A nativeWord)
      (actionAtI M (num M 66) (num M 7) (num M (carryIndex3005 a)) (num M j))
      (num M ([1,0,0,0,0,1,2,1,1,1,1].getD j 0)):=by
  have hf: j<fields .decision:=hj
  have hp:PairAt nativeWord (actionN .decision nativeCode.q (width nativeCode.q) (carryIndex3005 a) j)
      ([1,0,0,0,0,1,2,1,1,1,1].getD j 0):=by
    apply (parsed_action_pair native_parses (indexBound3005 a ha) hf).mpr
    rw [rowExact3005 a ha]
  rw [reservedQ2989,width66_2989] at hp
  rw [actionNumeral3005 A P]
  exact embedPair3005 A P _ _ _ hp

-- Real destination rank comparison, with variable packed W and its
-- physically retained header. Internal bit index j can be nonstandard
-- as a parameter but the actual bound j<7 forces one of the 7 numerals.
include P in
theorem carryDestination3005(a:Nat)(ha:a<4)(W:A.α)
    (hrank:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true)):
    ∀j,leP A j (num M 7)→ltI M j (num M 7)→
      ((M).bit (A.add (codeRowI M (num M 66) (num M 7) (num M (carryIndex3005 a))) j)
        (embedWord2973 A nativeWord)↔(M).bit (A.add (A.mul (num M 6) (num M 7)) j) W):=by
  intro j hj hlt
  obtain ⟨k,hk,rfl⟩:=finiteIndex2973 A P j 7 hj
  have hk':k<7:=Nat.lt_of_le_of_ne hk (fun he=>hlt.2 (congrArg (num M) he))
  have hd:∀t<width nativeCode.q,bitAt nativeWord
      (codeRowN .decision nativeCode.q (width nativeCode.q) (carryIndex3005 a)+t)↔
      bitAt nativeRankMarked2981 (6*width nativeCode.q+t):=by
    apply (parsed_dest_bits native_parses (indexBound3005 a ha) (rankRows_ok _) nativeRankMarkedPrefix2981 (by rw [reservedQ2989];decide)).mpr
    rw [rowExact3005 a ha]
  rw [reservedQ2989,width66_2989] at hd
  rw [codeRowNumeral3005 A P,←numMul2981 A P,←numAdd2973 A P,←numAdd2973 A P]
  exact (embedWordBit2973 A P _ _).trans ((hd k hk').trans (hrank _ (by omega)).symm)

#print axioms carryScanNumeral3005
#print axioms codeRowNumeral3005
#print axioms actionNumeral3005
#print axioms embedPair3005
#print axioms carryAction3005
#print axioms carryDestination3005
end ATG.PAResearch.L2781
