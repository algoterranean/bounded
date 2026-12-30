import LiteralGlobalRun3133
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

include P in
theorem phaseRowStep3133(n T origin row r0 p s h h0 b0 p0 d1 d2 W F:A.α)
    (g:phaseGraph3101 A p s h row r0 h0 b0 p0 d1 d2)
    (hsteps:ThreeSteps3077 A P n T (A.add origin r0) W F):
    Eval M (stepEnvI M q b n T (A.add origin row) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0):=by
  rcases g with h|h|h
  · rw [h.1];exact hsteps.1
  · rw [h.1,(C).addS,←scEq3005 A P];exact hsteps.2.1
  · rw [h.1,(C).addS,(C).addS,←scEq3005 A P,←scEq3005 A P];exact hsteps.2.2

-- Every literal owner, including nonstandard stroke/rewind indices,
-- supplies the actual dynStep, not only a list of local sample rows.
include P in
theorem literalOwnerStep3133(F N x u v T origin W row p s h:A.α)
    (g:literalOwnerRel3109 A P p s h row F N x u v)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hframe:PackedFullFrames3125 A P F N x u v T origin W)
    (hallroom:leP A (A.add origin (τ u v N)) T)
    (hn:leP A (A.mul three N) T)
    (hrank:∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true)):
    Eval M (stepEnvI M q b (A.mul three N) T (A.add origin row) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0):=by
  obtain ⟨start,L,i,a,pol,r0,hc,hl,hr,sat,pos,val,hs,hp,hv,hg⟩:=g
  obtain ⟨hN,_⟩:=literalTimeSpan3109 A P F N start L i a pol u v hcount hl
  have ht:=parserTimeMono3109 A P F N u v _ _ hcount hN (le_refl A C _)
  have hroom:leP A (A.add origin (τ u v (literalNext3109 A start i a))) T:=le_trans A C _ _ _ (add_mono_left A C _ _ origin ht) hallroom
  obtain ⟨hsg,hstr,hend,hrew⟩:=actualLiteralRun3133 A P F N x u v T origin W start L i a pol sat pos val hc hl hs hp hv hcount hframe hroom hn hrank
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
    rw [hE];exact hend
  · change row=A.add R k at hrow
    rw [hrow,←add_assoc A C,hR]
    exact hrew k ⟨p,hkp⟩

#print axioms phaseRowStep3133
#print axioms literalOwnerStep3133
end ATG.PAResearch.L2781
