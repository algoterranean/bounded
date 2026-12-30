import LocalDelimRun3141
import ActiveBounds3141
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
local notation "τ" => parserTime3093 A P
local notation "codeW" => embedWord2973 A nativeWord

def ActiveFrames3141(F N x u v T origin W bad B:A.α):Prop:=
  ∀row p s h,ltP A row (τ u v (A.add bad B))→leP A (A.add origin row) T→
    fullOwnerRel3117 A P p s h row F N x u v→RowFrame3021 A P q b (A.mul three N) T x W (A.add origin row) h s p A.zero

-- Actual delimiter step in the truncated prefix. If the delimiter is
-- first failed clause close, use the verified negative-close three
-- transitions in the *spliced* word, otherwise local source frames
-- suffice. No global satisfying-assignment premise.
include P in
theorem activeDelimStep3141(F N x u v T origin W row p s h bad B ep:A.α)
    (g:delimOwnerRel3117 A P p s h row F N x u v)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hb:ClauseGrammarI M B (RawWindowCode M (GlobalRawCode M F N) bad B))
    (hep:A.succ ep=B)(hclose:RawWindowCode M (GlobalRawCode M F N) bad B ep (oneA A))
    (hno:∀j,ltP A j bad→¬failedClauseRel3125 A P j F N x)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hactive:ltP A row (τ u v (A.add bad B)))
    (hframe:ActiveFrames3141 A P F N x u v T origin W bad B)
    (hallroom:leP A (A.add origin (τ u v (A.add bad B))) T)
    (hn:leP A (A.mul three N) T)(h1:leP A (oneA A) T)
    (hrank:∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true))
    (hfailed:ThreeSteps3077 A P (A.mul three N) T (A.add origin (τ u v (A.add bad ep))) W F):
    Eval M (stepEnvI M q b (A.mul three N) T (A.add origin row) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0):=by
  obtain ⟨start,L,i,r0,hc,hr,hph⟩:=g
  obtain ⟨hN,hlo,hhi⟩:=delimSpan3117 A P _ _ _ _ _ _ _ _ _ _ _ _ _ hcount hph hr
  have hstart:leP A (τ u v start) row:=le_trans A C _ _ _
    (parserTimeMono3109 A P F N u v _ _ hcount (add_ge_left A _ _) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hN)) hlo
  have hbefore:=activeClauseStart3141 A P F N u v row bad B start L hb hc hcount hstart hactive
  rcases hph with ⟨first,ho,hf,hph⟩|⟨sat,hclose',hs,hph⟩
  · have hi:i=A.zero:=clauseOpenUnique3093 A P _ L i hc ho
    subst i
    rw [(C).add0] at hr hf hph
    rw [hr] at hph
    have hend:=activeOpenEnd3141 A P F N u v bad B ep start L hb hep hclose hc hcount hbefore
    have hroom:=le_trans A C _ _ _ (add_mono_left A C _ _ origin (lt_le A _ _ hend)) hallroom
    have localFrame(r p s h:A.α)(ht:leP A r (τ u v (A.succ start)))(hr:leP A (A.add origin r) T)
        (ho:fullOwnerRel3117 A P p s h r F N x u v):RowFrame3021 A P q b (A.mul three N) T x W (A.add origin r) h s p A.zero:=
      hframe r p s h (le_lt_trans A C _ _ _ ht hend) hr ho
    exact phaseRowStep3133 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hph
      (actualOpenRun3141 A P F N x u v T origin W start L first hc hf hcount localFrame hn hroom hrank)
  · have hepi:A.succ i=L:=clauseCloseUnique3109 A P _ L i hc hclose'
    rw [hr] at hph
    rcases (le_lt_or_eq A C _ _).mp hbefore with hlt|he
    · obtain ⟨htrue,hend⟩:=firstFailurePrefix3133 A P F N x u v bad B ep start L hb hep hclose hcount hno hc hlt
      have hsat:sat=true:=hs.mpr ((closeHit3125 A P _ L i x hc hepi hclose').mpr htrue)
      subst sat
      have hroom:=le_trans A C _ _ _ (add_mono_left A C _ _ origin (lt_le A _ _ hend)) hallroom
      have localFrame(r p s h:A.α)(ht:leP A r (τ u v (A.add start L)))(hr:leP A (A.add origin r) T)
          (ho:fullOwnerRel3117 A P p s h r F N x u v):RowFrame3021 A P q b (A.mul three N) T x W (A.add origin r) h s p A.zero:=
        hframe r p s h (le_lt_trans A C _ _ _ ht hend) hr ho
      exact phaseRowStep3133 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hph
        (actualCloseRun3141 A P F N x u v T origin W start L i hg hc hepi hclose' htrue hcount localFrame hn h1 hroom hrank)
    · subst start
      have hL:=clauseLengthUnique3109 A P _ _ _ _ hc hb
      rw [hL] at hepi
      have hi:i=ep:=(C).inj _ _ (hepi.trans hep.symm)
      subst i
      exact phaseRowStep3133 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hph hfailed

#print axioms activeDelimStep3141
end ATG.PAResearch.L2781
