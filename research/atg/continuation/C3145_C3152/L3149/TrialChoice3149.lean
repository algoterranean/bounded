import FailedIncrement3141
import FailedOverflow3141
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

-- Uniform complete failure-case choice for each represented assignment:
-- first bad clause, first zero bit within physical width, or overflow.
-- Actual L2949 PA induction obtains the bit cut, L3125 obtains bad
-- clause. Bounds are internal polynomial arithmetic in N and τ(N).
include P in
theorem failureChoice3149(F N x u v T origin W0:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hf:¬∀start L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L)→
      RawHitI M (RawWindowCode M (GlobalRawCode M F N) start L) (fun i=>(M).bit i x))
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hframe:PackedFullFrames3125 A P F N x u v T origin W0)
    (hp:leP A (A.succ (A.mul three N)) T)
    (hroom:leP A (A.add (A.add (A.add origin (τ u v N)) (A.succ (A.mul three N))) (A.succ (A.mul three N))) T)
    (hrank0:∀z:Nat,z<476→((M).bit (num M z) W0↔nativeRankMarked2981.getD z false=true)):
    let n:=A.mul three N
    ∃bad B ep W,let R:=A.add origin (τ u v (A.add bad B))
      let head:=s3 (A.mul three (A.add bad ep))
      failedClauseRel3125 A P bad F N x∧
      (∀z,ltP A z bad→¬failedClauseRel3125 A P z F N x)∧
      Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true))∧
      (∀row,ltP A row (τ u v (A.add bad B))→Eval M (stepEnvI M q b n T (A.add origin row) A.zero)
        (stringsI M codeW W F) (dynStep .decision (free 4) 0))∧
      ((∀k,leP A k n→Eval M (stepEnvI M q b n T (A.add R k) A.zero)
           (stringsI M codeW W F) (dynStep .decision (free 4) 0))∧
         lowerOnes2941 A P x n∧RowFrame3021 A P q b n T x W (A.add R (A.succ n)) head (num M 67) (A.succ n) n
       ∨∃cut,ltP A cut n∧lowerOnes2941 A P x cut∧¬(M).bit cut x∧
         (∀k,leP A k cut→Eval M (stepEnvI M q b n T (A.add R k) A.zero)
           (stringsI M codeW W F) (dynStep .decision (free 4) 0))∧
         (∀k,leP A k cut→Eval M (stepEnvI M q b n T (A.add (A.add R (A.succ cut)) k) A.zero)
           (stringsI M codeW W F) (dynStep .decision (free 4) 0))∧
         RowFrame3021 A P q b n T (A.succ x) W (A.add (A.add R (A.succ cut)) (A.succ cut)) head (num M 3) A.zero A.zero):=by
  classical
  dsimp only
  let n:=A.mul three N
  have hbad:∃bad,failedClauseRel3125 A P bad F N x:=by
    push_neg at hf
    obtain ⟨start,L,hc,hfail⟩:=hf
    obtain ⟨ep,he,_,hclose,_⟩:=hc.2
    have hep:A.succ ep=L:=by rw [←scEq3005 A P];exact he
    exact ⟨start,L,ep,hc,hep,hclose,hfail⟩
  obtain ⟨bad,hbad,hno⟩:=firstFailure3125 A P F N x hbad
  obtain ⟨B,ep,hb,hep,hclose,hfail⟩:=hbad
  let R:=A.add origin (τ u v (A.add bad B))
  have hR:leP A R (A.add origin (τ u v N)):=
    add_mono_left A C _ _ origin (parserTimeMono3109 A P F N u v _ _ hcount (clauseEndBound3141 A P F N bad B hb) (le_refl A C _))
  have hbase:leP A (A.add R (A.succ n)) (A.add (A.add origin (τ u v N)) (A.succ n)):=by
    rw [add_comm A C R,add_comm A C (A.add origin (τ u v N))]
    exact add_mono_left A C _ _ _ hR
  have hfin:leP A (A.add (A.add R (A.succ n)) (A.succ n)) T:=by
    apply le_trans A C _ _ _ _ hroom
    rw [add_comm A C (A.add R (A.succ n)),add_comm A C (A.add (A.add origin (τ u v N)) (A.succ n))]
    exact add_mono_left A C _ _ _ hbase
  have hn:leP A n T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hp
  have h1:leP A (oneA A) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr (succ_pos A C _)) hp
  obtain ⟨cut,hck,hl,he⟩:=firstZero2949 A P x n
  rcases (le_lt_or_eq A C _ _).mp hck with hlt|heq
  · have hz:¬(M).bit cut x:=he.resolve_left (fun he=>ATG.PAResearch.L2525.lt_irrefl A C _ (he ▸ hlt))
    have hsucc:leP A (A.succ cut) (A.succ n):=lt_le A _ _ ((lt_succ_le A C _ _).mpr ((succ_le_lt A C _ _).mpr hlt))
    have hfin':leP A (A.add (A.add R (A.succ cut)) (A.succ cut)) T:=by
      have h1:=add_mono_left A C _ _ R hsucc
      have h2:=add_mono_left A C _ _ (A.add R (A.succ n)) hsucc
      have hh:=add_mono_left A C _ _ (A.succ cut) h1
      rw [add_comm A C (A.succ cut),add_comm A C (A.succ cut)] at hh
      exact le_trans A C _ _ _ (le_trans A C _ _ _ hh h2) hfin
    obtain ⟨W,hst,hrank,_,hparser,hcarry,hrew,hexit⟩:=failedIncrement3141 A P F N x u v T origin W0 bad B ep cut hg hb hep hclose hfail hno hcount hframe hn h1 hlt hl hz hfin' hrank0
    exact ⟨bad,B,ep,W,⟨B,ep,hb,hep,hclose,hfail⟩,hno,hst,hrank,hparser,Or.inr ⟨cut,hlt,hl,hz,hcarry,hrew,hexit⟩⟩
  · subst cut
    obtain ⟨W,hst,hrank,_,hparser,hcarry,hexit⟩:=failedOverflow3141 A P F N x u v T origin W0 bad B ep hg hb hep hclose hfail hno hcount hframe hn h1 hl
      (le_trans A C _ _ _ (add_ge_left A _ _) hfin) hp hrank0
    exact ⟨bad,B,ep,W,⟨B,ep,hb,hep,hclose,hfail⟩,hno,hst,hrank,hparser,Or.inl ⟨hcarry,hl,hexit⟩⟩

#print axioms failureChoice3149
end ATG.PAResearch.L2781
