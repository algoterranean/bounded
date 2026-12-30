import LocalLiteralRun3141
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
local notation "s3" => fun z=>sc M (sc M (sc M z))
local notation "τ" => parserTime3093 A P
local notation "codeW" => embedWord2973 A nativeWord

-- Every literal owner, including nonstandard stroke/rewind indices,
-- supplies the actual dynStep, not only a list of local sample rows.
include P in
theorem activeLiteralStep3141(F N x u v T origin W row p s h bad B ep:A.α)
    (g:literalOwnerRel3109 A P p s h row F N x u v)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hb:ClauseGrammarI M B (RawWindowCode M (GlobalRawCode M F N) bad B))
    (hep:A.succ ep=B)(hclose:RawWindowCode M (GlobalRawCode M F N) bad B ep (oneA A))
    (hactive:ltP A row (τ u v (A.add bad B)))
    (hframe:∀row p s h,ltP A row (τ u v (A.add bad B))→leP A (A.add origin row) T→
      fullOwnerRel3117 A P p s h row F N x u v→RowFrame3021 A P q b (A.mul three N) T x W (A.add origin row) h s p A.zero)
    (hallroom:leP A (A.add origin (τ u v (A.add bad B))) T)
    (hn:leP A (A.mul three N) T)
    (hrank:∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true)):
    Eval M (stepEnvI M q b (A.mul three N) T (A.add origin row) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0):=by
  obtain ⟨start,L,i,a,pol,r0,hc,hl,hr,sat,pos,val,hs,hp,hv,hg⟩:=g
  obtain ⟨hlo,_⟩:=literalPhaseBounds3109 A P _ _ _ _ _ _ _ _ _ _ hg
  rw [hr] at hlo
  have htn:leP A (A.add start i) N:=by
    rcases hl.1 with h|h
    · exact lt_le A _ _ ((strictPA3085 A P _ _).mp h.2.2.1)
    · exact lt_le A _ _ ((strictPA3085 A P _ _).mp h.2.2.1)
  have hstart:leP A (τ u v start) row:=le_trans A C _ _ _ (parserTimeMono3109 A P F N u v _ _ hcount (add_ge_left A _ _) htn) hlo
  have hbefore:=activeClauseStart3141 A P F N u v row bad B start L hb hc hcount hstart hactive
  have hend:=activeLiteralEnd3141 A P F N u v bad B ep start L i a pol hb hep hclose hc hl hcount hbefore
  have hroom:leP A (A.add origin (τ u v (literalNext3109 A start i a))) T:=le_trans A C _ _ _
    (add_mono_left A C _ _ origin (lt_le A _ _ hend)) hallroom
  have localFrame(r p s h:A.α)(ht:leP A r (τ u v (literalNext3109 A start i a)))(hr:leP A (A.add origin r) T)
      (ho:fullOwnerRel3117 A P p s h r F N x u v):RowFrame3021 A P q b (A.mul three N) T x W (A.add origin r) h s p A.zero:=
    hframe r p s h (le_lt_trans A C _ _ _ ht hend) hr ho
  obtain ⟨hsg,hstr,hend',hrew⟩:=actualLiteralRun3141 A P F N x u v T origin W start L i a pol sat pos val hc hl hs hp hv hcount localFrame hroom hn hrank
  rw [hr] at hg
  let r:=τ u v (A.add start i)
  let S:=A.add r three
  let E:=A.add S (A.mul three (A.succ a))
  let R:=A.add E three
  have hS:A.add origin S=s3 (A.add origin r):=by dsimp [S];rw [addThree3109 A P];simp only [scEq3005 A P,(C).addS]
  have hE:A.add origin E=A.add (s3 (A.add origin r)) (A.mul three (A.succ a)):=by dsimp [E];rw [←add_assoc A C,hS]
  have hR:A.add origin R=s3 (A.add (s3 (A.add origin r)) (A.mul three (A.succ a))):=by dsimp [R];rw [←add_assoc A C,hE,addThree3109 A P]
  rcases hg with g|⟨k,hk,g⟩|g|⟨k,hkp,hrow,_,_⟩
  · exact phaseRowStep3133 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g hsg
  · have hr':A.add origin (A.add S (A.mul three k))=A.add (s3 (A.add origin r)) (A.mul three k):=by rw [←add_assoc A C,hS]
    refine phaseRowStep3133 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g ?_
    rw [hr']
    exact hstr k ((lt_succ_le A C _ _).mpr hk)
  · refine phaseRowStep3133 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g ?_
    rw [hE];exact hend'
  · change row=A.add R k at hrow
    rw [hrow,←add_assoc A C,hR]
    exact hrew k ⟨p,hkp⟩

#print axioms activeLiteralStep3141
end ATG.PAResearch.L2781
