import DelimRun3125
import FusedGrid3045
import InteriorSplice3149
import DynamicReset3149
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "three" => num M 3
local notation "s3" => fun z=>sc M (sc M (sc M z))
local notation "τ" => parserTime3093 A P
local notation "codeW" => embedWord2973 A nativeWord

-- Actual failing closing token: the last input bit is held and the
-- state6 carry begins with head1/cursor0. Splice at this exact row,
-- preserving every earlier parser owner (not any later unreachable
-- purported continuation of the original assignment).
include P in
theorem failedCarryPreserve3173(F N x u v T origin W0 start L ep cut:A.α)
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L))
    (hep:A.succ ep=L)
    (hclose:RawWindowCode M (GlobalRawCode M F N) start L ep (oneA A))
    (hfail:¬RawHitI M (RawWindowCode M (GlobalRawCode M F N) start L) (fun i=>(M).bit i x))
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hframe:PackedFullFrames3125 A P F N x u v T origin W0)
    (hn:leP A (A.mul three N) T)(h1:leP A (oneA A) T)
    (ht:leP A (A.add origin (τ u v (A.add start L))) T)
    (hrank0:∀z:Nat,z<476→((M).bit (num M z) W0↔nativeRankMarked2981.getD z false=true)):
    let t:=A.add start ep
    let r:=A.add origin (τ u v t)
    let R:=A.add origin (τ u v (A.add start L))
    let n:=A.mul three N
    let head:=s3 (A.mul three t)
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
       (∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true))∧
       (∀i,leP A i T→ltP A i R→RowAgree3149 A P n T i W0 W)∧
       (∀row y h s p cursor,leP A row T→ltP A row R→
         RowFrame3021 A P q b n T y W0 row h s p cursor→RowFrame3021 A P q b n T y W row h s p cursor)∧
       (∀i,ltP A i T→ltP A (sc M i) R→
         (Eval M (stepEnvI M q b n T i A.zero) (stringsI M codeW W0 F) (dynStep .decision (free 4) 0)↔
          Eval M (stepEnvI M q b n T i A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)))∧
       ThreeSteps3077 A P n T r W F∧
       (∀k,leP A (A.add R k) T→leP A k cut→
         RowFrame3021 A P q b n T x W (A.add R k) head (num M 6) (A.succ k) k)∧
       (∀k p,leP A (A.add (A.add R (A.succ cut)) k) T→A.add k p=cut→
         RowFrame3021 A P q b n T (A.succ x) W (A.add (A.add R (A.succ cut)) k) head (num M 2) p A.zero)∧
       (∀k,leP A (A.add (A.add R (A.succ cut)) k) T→ltP A cut k→
         RowFrame3021 A P q b n T (A.succ x) W (A.add (A.add R (A.succ cut)) k) head (num M 3) A.zero A.zero):=by
  dsimp only
  let t:=A.add start ep
  let r:=A.add origin (τ u v t)
  let R:=A.add origin (τ u v (A.add start L))
  let n:=A.mul three N
  let head:=s3 (A.mul three t)
  have hraw:GlobalRawCode M F N t (nv M 1):=by
    rw [numNV3085 A P,show num M 1=oneA A from zero_add A C _]
    exact hclose.2
  have hnext:A.add start L=A.succ t:=by rw [←hep,(C).addS]
  have hτ:τ u v (A.succ t)=A.add (τ u v t) three:=
    (simpleTokenChrono3093 A P F N u v t 1 (Or.inr rfl) hraw hcount).trans (addThree3109 A P _).symm
  have hR:R=s3 r:=by dsimp [R,r];rw [hnext];exact shiftedTokenEnd3125 A P F N u v origin t 1 (Or.inr rfl) hraw hcount
  have hh:false=true↔ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F N) start L) x ep:=by
    exact ⟨fun h=>False.elim (Bool.noConfusion h),fun h=>False.elim (hfail ((closeHit3125 A P _ L ep x hc hep hclose).mp h))⟩
  obtain ⟨f0,f1,f2⟩:=delimPackedFrames3117 A P F N x u v T origin W0 start L ep (clauseMode3077 false) hframe hc
    (by rw [←hτ,←hnext];exact ht)
    (fun p s h row hph=>Or.inr ⟨false,hclose,hh,hph⟩)
  obtain ⟨W1,_,_,hrank1,hcarry,hrew,hexit⟩:=fusedGrid3045 A P n T x head R cut
  obtain ⟨W,hst,hrank,hpreA,hpostA,hdy,_⟩:=interiorSplice3149 A P n T R W0 W1 F hrank0 hrank1
  have hpre(i y h s p cursor:A.α)(ht:leP A i T)(hi:ltP A i R)
      (f:RowFrame3021 A P q b n T y W0 i h s p cursor):RowFrame3021 A P q b n T y W i h s p cursor:=
    rowFrameTransfer3149 A P n T i y h s p cursor W0 W (hpreA i ht hi) f
  have hpost(i y h s p cursor:A.α)(ht:leP A i T)(hi:leP A R i)
      (f:RowFrame3021 A P q b n T y W1 i h s p cursor):RowFrame3021 A P q b n T y W i h s p cursor:=
    rowFrameTransfer3149 A P n T i y h s p cursor W1 W (hpostA i ht hi) f
  have step(z:A.α):ltP A z (sc M z):=by rw [scEq3005 A P];exact lt_self_succ A C _
  have h2:ltP A (sc M (sc M r)) R:=by rw [hR];exact step _
  have h1':ltP A (sc M r) R:=lt_trans A C _ _ _ (step _) h2
  have h0:ltP A r R:=lt_trans A C _ _ _ (step _) h1'
  have htrow(z:A.α)(hz:ltP A z R):leP A z T:=lt_le A _ _ (lt_le_trans A C _ _ _ hz ht)
  have g0:=hpre _ _ _ _ _ _ (htrow _ h0) h0 f0
  have g1:=hpre _ _ _ _ _ _ (htrow _ h1') h1' f1
  have g2:=hpre _ _ _ _ _ _ (htrow _ h2) h2 f2
  have carry(k:A.α)(hk:leP A (A.add R k) T)(hkc:leP A k cut):
      RowFrame3021 A P q b n T x W (A.add R k) head (num M 6) (A.succ k) k:=
    hpost _ _ _ _ _ _ hk (add_ge_left A _ _) (hcarry k hk hkc)
  have g3:=carry A.zero (by rw [(C).add0];exact ht) (zero_le A C _)
  rw [(C).add0,hR] at g3
  refine ⟨W,hst,hrank,hpreA,hpre,hdy,?_,carry,?_,?_⟩
  · exact closeGrammarStep3085 A P F N t T x r W false hraw hn h1 hrank g0 g1 g2 g3
  · intro k p hk he
    exact hpost _ _ _ _ _ _ hk (le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)) (hrew k p hk he)
  · intro k hk he
    exact hpost _ _ _ _ _ _ hk (le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)) (hexit k hk he)

#print axioms failedCarryPreserve3173
end ATG.PAResearch.L2781
