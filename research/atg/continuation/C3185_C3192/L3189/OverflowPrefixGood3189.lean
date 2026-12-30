import OverflowGood3189
import PrefixJoin3149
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

-- Actual induction step: any existing complete computation prefix
-- ending at the current trial's parser start, after one failed
-- non-overflow assignment, extends to a complete computation prefix
-- ending at the next represented assignment's parser start.
include P in
theorem overflowPrefix3189(F N x u v T origin W0 bad B ep:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hb:ClauseGrammarI M B (RawWindowCode M (GlobalRawCode M F N) bad B))
    (hep:A.succ ep=B)(hclose:RawWindowCode M (GlobalRawCode M F N) bad B ep (oneA A))
    (hfail:¬RawHitI M (RawWindowCode M (GlobalRawCode M F N) bad B) (fun i=>(M).bit i x))
    (hno:∀j,ltP A j bad→¬failedClauseRel3125 A P j F N x)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hframe:PackedFullFrames3125 A P F N x u v T origin W0)
    (hOrigin:leP A (A.mul three N) origin)
    (hGood:GoodPrefix3181 A P (A.mul three N) T origin W0)
    (horigpos:ltP A A.zero origin)
    (hprefix:PrefixSteps3149 A P (A.mul three N) T origin W0 F)
    (hn:leP A (A.mul three N) T)(h1:leP A (oneA A) T)
    (hlower:lowerOnes2941 A P x (A.mul three N))
    (hroom:leP A (A.add (A.add origin (τ u v (A.add bad B))) (A.succ (A.mul three N))) T)
    (hrank0:∀z:Nat,z<476→((M).bit (num M z) W0↔nativeRankMarked2981.getD z false=true)):
    let n:=A.mul three N
    let R:=A.add origin (τ u v (A.add bad B))
    let Z:=A.add R (A.succ n)
    let head:=s3 (A.mul three (A.add bad ep))
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true))∧
      RowAgree3149 A P n T A.zero W0 W∧
      PrefixSteps3149 A P n T Z W F∧
      GoodPrefix3181 A P n T Z W∧
      RowFrame3021 A P q b n T x W Z head (num M 67) (A.succ n) n:=by
  dsimp only
  let n:=A.mul three N
  let R:=A.add origin (τ u v (A.add bad B))
  let Z:=A.add R (A.succ n)
  let head:=s3 (A.mul three (A.add bad ep))
  have hR:leP A R T:=le_trans A C _ _ _ (add_ge_left A _ _) hroom
  have horigin:leP A origin T:=le_trans A C _ _ _ (add_ge_left A _ _) hR
  have hpos:ltP A origin R:=by
    have htok:ltP A A.zero (A.add bad B):=by rw [←hep,(C).addS];exact succ_pos A C _
    have hτ:=parserTimesOrdered3093 A P F N u v A.zero (A.add bad B) hcount htok (clauseEndBound3141 A P F N bad B hb)
    have hz:τ u v A.zero=A.zero:=by unfold parserTime3093;rw [hcount.1,(C).mul0,(C).add0]
    change ltP A (τ u v A.zero) (τ u v (A.add bad B)) at hτ
    rw [hz] at hτ
    have hh:=add_lt_mono_left A C _ _ origin hτ
    rw [(C).add0] at hh;exact hh
  have hp:leP A (A.succ n) T:=le_trans A C _ _ _ (add_ge_right A C _ _) hroom
  obtain ⟨W,hst,hrank,hpreA,_,hdy,hparser,hcarry,hgoodZ,hend⟩:=failedOverflow3189 A P F N x u v T origin W0 bad B ep hg hb hep hclose hfail hno hcount hOrigin horigpos hGood hframe hn h1 hlower hroom hp hrank0
  have hpre1:PrefixSteps3149 A P n T origin W F:=interiorPrefixTransfer3149 A P n T origin R W0 W F hpos horigin hprefix hdy
  have hpreR:PrefixSteps3149 A P n T R W F:=appendPrefix3149 A P n T origin _ W F hpre1 hparser
  have hpreZ:PrefixSteps3149 A P n T Z W F:=appendPrefix3149 A P n T R (A.succ n) W F hpreR
    (fun k hk=>hcarry k ((lt_succ_le A C _ _).mp hk))
  exact ⟨W,hst,hrank,hpreA A.zero (zero_le A C _) (lt_trans A C _ _ _ horigpos hpos),hpreZ,hgoodZ,hend⟩

#print axioms overflowPrefix3189
end ATG.PAResearch.L2781
