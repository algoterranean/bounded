import FailParser3141
import ParserTransfer3181
import GoodJoin3181
import CarryGood3181
import ExistingIncrement3141
import CarryInit3173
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

-- Completed false trial for an assignment with a zero bit: all
-- parser rows up to first failed clause, then all carry and rewind
-- transitions, into reset state3 for the *next* actual assignment.
include P in
theorem failedIncrementPreserve3189(F N x u v T origin W0 bad B ep cut:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hb:ClauseGrammarI M B (RawWindowCode M (GlobalRawCode M F N) bad B))
    (hep:A.succ ep=B)(hclose:RawWindowCode M (GlobalRawCode M F N) bad B ep (oneA A))
    (hfail:¬RawHitI M (RawWindowCode M (GlobalRawCode M F N) bad B) (fun i=>(M).bit i x))
    (hno:∀j,ltP A j bad→¬failedClauseRel3125 A P j F N x)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hOrigin:leP A (A.mul three N) origin)(hPos:ltP A A.zero origin)
    (hGood:GoodPrefix3181 A P (A.mul three N) T origin W0)
    (hframe:PackedFullFrames3125 A P F N x u v T origin W0)
    (hn:leP A (A.mul three N) T)(h1:leP A (oneA A) T)
    (hc:ltP A cut (A.mul three N))(hlower:lowerOnes2941 A P x cut)(hz:¬(M).bit cut x)
    (hfinal:leP A (A.add (A.add (A.add origin (τ u v (A.add bad B))) (A.succ cut)) (A.succ cut)) T)
    (hrank0:∀z:Nat,z<476→((M).bit (num M z) W0↔nativeRankMarked2981.getD z false=true)):
    let n:=A.mul three N
    let R:=A.add origin (τ u v (A.add bad B))
    let H:=A.add R (A.succ cut)
    let Z:=A.add H (A.succ cut)
    let head:=s3 (A.mul three (A.add bad ep))
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true))∧
      (∀i,leP A i T→ltP A i R→RowAgree3149 A P n T i W0 W)∧
      (∀row y h s p cursor,leP A row T→ltP A row R→
         RowFrame3021 A P q b n T y W0 row h s p cursor→RowFrame3021 A P q b n T y W row h s p cursor)∧
      (∀i,ltP A i T→ltP A (sc M i) R→
        (Eval M (stepEnvI M q b n T i A.zero) (stringsI M codeW W0 F) (dynStep .decision (free 4) 0)↔
         Eval M (stepEnvI M q b n T i A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)))∧
      (∀row,ltP A row (τ u v (A.add bad B))→Eval M (stepEnvI M q b n T (A.add origin row) A.zero)
        (stringsI M codeW W F) (dynStep .decision (free 4) 0))∧
      (∀k,leP A k cut→Eval M (stepEnvI M q b n T (A.add R k) A.zero)
        (stringsI M codeW W F) (dynStep .decision (free 4) 0))∧
      (∀k,leP A k cut→Eval M (stepEnvI M q b n T (A.add H k) A.zero)
        (stringsI M codeW W F) (dynStep .decision (free 4) 0))∧
      GoodPrefix3181 A P n T Z W∧
      RowFrame3021 A P q b n T (A.succ x) W Z head (num M 3) A.zero A.zero:=by
  dsimp only
  let n:=A.mul three N
  let R:=A.add origin (τ u v (A.add bad B))
  let H:=A.add R (A.succ cut)
  let Z:=A.add H (A.succ cut)
  let head:=s3 (A.mul three (A.add bad ep))
  have ht:leP A R T:=le_trans A C _ _ _ (add_ge_left A _ _) (le_trans A C _ _ _ (add_ge_left A _ _) hfinal)
  have hhead:leP A head (A.succ n):=by
    have he:head=A.mul three (A.add bad B):=by
      dsimp [head];rw [←hep,(C).addS,tokenAdvance3085 A P]
    rw [he]
    exact le_trans A C _ _ _ (mul_mono_left A C _ _ three (clauseEndBound3141 A P F N bad B hb)) (lt_le A _ _ (lt_self_succ A C _))
  obtain ⟨W,hstatic,hrank,hpreA,hpre,hdy,hfailed,hcarry,hrew,hexit⟩:=failedCarryPreserve3173 A P F N x u v T origin W0 bad B ep cut hb hep hclose hfail hcount hframe hn h1 ht hrank0
  have hactive:=spliceActiveFrames3141 A P F N x u v T origin W0 W bad B hframe hpre
  have parser:=failedParser3141 A P F N x u v T origin W bad B ep hg hb hep hclose hno hcount hactive ht hn h1 hrank hfailed
  obtain ⟨hctr,hcend,hrw,hrend⟩:=incrementExisting3141 A P n T x head R cut F W hn hhead hc hlower hz hfinal hrank hcarry hrew hexit
  have hOriginR:leP A origin R:=add_ge_left A _ _
  have hOriginT:leP A origin T:=le_trans A C _ _ _ hOriginR ht
  have old:=goodTransfer3181 A P n T origin R W0 W hOriginR hOriginT hGood hpreA
  have hcountB:leP A (τ u v (A.add bad B)) (A.succ (τ u v N)):=le_trans A C _ _ _
    (parserTimeMono3109 A P F N u v _ _ hcount (clauseEndBound3141 A P F N bad B hb) (le_refl A C _))
    (lt_le A _ _ (lt_self_succ A C _))
  have hParser:=parserTransfer3181 A P F N x u v T origin (τ u v (A.add bad B)) W0 W hg hcount hframe hOrigin hcountB ht hpreA
  have goodR:=goodAppend3181 A P n T origin (τ u v (A.add bad B)) W old hParser
  have htH:leP A H T:=le_trans A C _ _ _ (add_ge_left A _ _) hfinal
  have hStart:leP A (oneA A) R:=(succ_le_lt A C _ _).mpr (lt_le_trans A C _ _ _ hPos hOriginR)
  have goodH:GoodPrefix3181 A P n T H W:=goodAppend3181 A P n T R (A.succ cut) W goodR (fun k hk=>by
    have hkle:= (lt_succ_le A C _ _).mp hk
    have hti:=le_trans A C _ _ _ (add_mono_left A C _ _ R (lt_le A _ _ hk)) htH
    exact carryGood3181 A P n T x W R head k hStart hhead hti hn (hcarry k hti hkle))
  have goodZ:GoodPrefix3181 A P n T Z W:=goodAppend3181 A P n T H (A.succ cut) W goodH (fun k hk=>by
    obtain ⟨p,hkp⟩:=(lt_succ_le A C _ _).mp hk
    have hti:=le_trans A C _ _ _ (add_mono_left A C _ _ H (lt_le A _ _ hk)) hfinal
    have hpc:leP A p cut:=hkp ▸ add_ge_right A C _ _
    have hpH:leP A p H:=le_trans A C _ _ _ hpc (le_trans A C _ _ _ (lt_le A _ _ hc) (le_trans A C _ _ _ hOrigin (le_trans A C _ _ _ hOriginR (add_ge_left A _ _))))
    exact rewindGood3181 A P n T (A.succ x) W H head k p hpH hhead hti hn (hrew k p hti hkp))
  refine ⟨W,hstatic,hrank,hpreA,hpre,hdy,parser,?_,?_,goodZ,hexit (A.succ cut) hfinal (lt_self_succ A C _)⟩
  · intro k hk
    rcases (le_lt_or_eq A C _ _).mp hk with hl|rfl
    · exact hctr k hl
    · exact hcend
  · intro k hk
    rcases (le_lt_or_eq A C _ _).mp hk with hl|rfl
    · exact hrw k hl
    · exact hrend

#print axioms failedIncrementPreserve3189
end ATG.PAResearch.L2781
