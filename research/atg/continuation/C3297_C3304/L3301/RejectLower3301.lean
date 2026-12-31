import LastAssignment3165
import FailedLower3301
import TerminalReject3165
import OverflowPrefixGood3189
import TerminalShape3189
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.PAResearch.L3093 ATG.PAResearch.NativeDynamic2957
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
local notation "s3" => fun z=>sc M (sc M (sc M z))
include P in
theorem terminalRejectLower3301(F N u v T p r:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hp:PowGraph A P (twoA A) (A.mul three N) p)
    (hr:PowGraph A P (twoA A) (A.succ (A.mul three N)) r)
    (hdouble:r=A.add p p)
    (hfailed:∀x,leP A p x→ltP A x r→¬∀start L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L)→
      RawHitI M (RawWindowCode M (GlobalRawCode M F N) start L) (fun i=>(M).bit i x))
    (hn:leP A (A.mul three N) T)(h1:leP A (oneA A) T)
    (hroom:leP A (A.add (parserStart3085 A (A.mul three N)) (A.mul (trialBudget3157 A P N u v) p)) T):
    let n:=A.mul three N
    ∃x Z head W,A.succ x=r∧leP A p Z∧leP A Z T∧
      Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))∧
      Init3173 A P W n T F∧
      PrefixSteps3149 A P n T Z W F∧
      GoodPrefix3181 A P n T Z W∧
      shapeI2997 M q b n T Z W∧
      (M).bit (stateAtI M q b n T Z (sc M q)) W∧
      RowFrame3021 A P q b n T x W Z head (num M 67) (A.succ n) n:=by
  classical
  dsimp only
  let n:=A.mul three N
  let init:=parserStart3085 A n
  let budget:=trialBudget3157 A P N u v
  obtain ⟨k,hk⟩:=powTwoPos3165 A P n p hp
  have hkp: A.succ k=p:=by rw [zero_add A C] at hk;exact hk
  have hlt:ltP A k p:=hkp ▸ lt_self_succ A C k
  let x:=A.add p k
  have hlast:A.succ x=r:=by dsimp [x];rw [←(C).addS,hkp,←hdouble]
  have hx:=assignmentIndex2941 A P n p k hp hlt
  have hones:=lastAssignment3165 A P n p r x hp hr hx hlast
  obtain ⟨origin,W0,hLower,ho,hw⟩:=prefixFailedInduction3301 A P F N u v T p r p hg hc hp hr hdouble (le_refl A C _)
    (fun j hj=>hfailed _ (add_ge_left A _ _) (hdouble.symm ▸ add_lt_mono_left A C _ _ p (lt_trans A C _ _ _ (lt_self_succ A C _) hj))) hn h1 hroom k hlt
  have hbudget:leP A (A.add origin budget) T:=by
    have h:=roomAdvance3157 A P init k budget origin (A.add origin budget) ho (le_refl A C _)
    rw [hkp] at h
    exact le_trans A C _ _ _ h hroom
  obtain ⟨W0',⟨⟨⟨_,hrank,hprefix,_⟩,hpos,hinit⟩,hOrigin,hGood⟩,hframe⟩:=readyAttach3189 A P F N x u v T origin W0 hg hc hw
    (le_trans A C _ _ _ (add_ge_left A _ _) hbudget)
  have hf:=hfailed x (add_ge_left A _ _) (hlast ▸ lt_self_succ A C x)
  push_neg at hf
  obtain ⟨start,L,hcl,hfail⟩:=hf
  obtain ⟨ep,he,_,hclose,_⟩:=hcl.2
  have hep:A.succ ep=L:=by rw [←scEq3005 A P];exact he
  obtain ⟨bad,⟨B,ep',hb,hep',hclose',hfail'⟩,hno⟩:=firstFailure3125 A P F N x ⟨start,L,ep,hcl,hep,hclose,hfail⟩
  have ht:=le_trans A C _ _ _ (trialRejectBound3165 A P F N u v origin bad B hb hc) hbudget
  obtain ⟨W,hst,hrank',hagree,hprefix',hGoodZ,hend⟩:=overflowPrefix3189 A P F N x u v T origin W0' bad B ep' hg hb hep' hclose' hfail' hno hc hframe hOrigin hGood hpos hprefix hn h1 hones ht hrank
  have hhead:leP A (s3 (A.mul three (A.add bad ep'))) (A.succ n):=by
    have he:s3 (A.mul three (A.add bad ep'))=A.mul three (A.add bad B):=by rw [←hep',(C).addS,tokenAdvance3085 A P]
    rw [he]
    exact le_trans A C _ _ _ (mul_mono_left A C _ _ three (clauseEndBound3141 A P F N bad B hb)) (lt_le A _ _ (lt_self_succ A C _))
  obtain ⟨hs,hbit⟩:=terminalShape3189 A P n T x W _ _ (A.succ n) n false hhead hn (add_ge_right A C _ _) ht hend
  have hltFinal:ltP A k (A.add (A.add origin (τ u v (A.add bad B))) (A.succ n)):=by
    have hlt':ltP A (A.add origin (τ u v (A.add bad B))) (A.add (A.add origin (τ u v (A.add bad B))) (A.succ n)):=by
      have h:=add_lt_mono_left A C A.zero (A.succ n) (A.add origin (τ u v (A.add bad B))) (succ_pos A C _)
      rwa [(C).add0] at h
    exact le_lt_trans A C _ _ _ (le_trans A C _ _ _ hLower (add_ge_left A _ _)) hlt'
  have hpZ:leP A p (A.add (A.add origin (τ u v (A.add bad B))) (A.succ n)):=hkp ▸ (succ_le_lt A C _ _).mpr hltFinal
  exact ⟨x,_,_,W,hlast,hpZ,ht,hst,hrank',(initialAgree3165 A P n T W0' W F hagree).mp hinit,hprefix',hGoodZ,hs,hbit,hend⟩
#print axioms terminalRejectLower3301
end ATG.PAResearch.L2781
