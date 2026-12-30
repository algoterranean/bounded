import LastAssignment3165
import AllFailedInduction3157
import OverflowPrefix3165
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
theorem trialRejectBound3165(F N u v origin bad B:A.α)
    (hb:ClauseGrammarI M B (RawWindowCode M (GlobalRawCode M F N) bad B))
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v):
    leP A (A.add (A.add origin (τ u v (A.add bad B))) (A.succ (A.mul three N)))
      (A.add origin (trialBudget3157 A P N u v)):=by
  let n:=A.mul three N
  have hτ:=parserTimeMono3109 A P F N u v _ _ hc (clauseEndBound3141 A P F N bad B hb) (le_refl A C _)
  have h:=add_mono_left A C _ _ origin hτ
  have h':=add_mono_left A C _ _ (A.succ n) h
  rw [add_comm A C (A.succ n),add_comm A C (A.succ n)] at h'
  apply le_trans A C _ _ _ h'
  rw [add_assoc A C]
  apply add_mono_left A C
  unfold trialBudget3157
  have hle:leP A (A.succ n) (A.succ (A.succ n)):=lt_le A _ _ (lt_self_succ A C _)
  have hh:=add_mono_left A C _ _ (τ u v N) hle
  apply le_trans A C _ _ _ hh
  have hbase:=le_trans A C _ _ _ (add_ge_left A (τ u v N) n) (add_ge_left A _ n)
  have hplus:=add_mono_left A C _ _ (A.succ (A.succ n)) hbase
  rw [add_comm A C (A.succ (A.succ n)),add_comm A C (A.succ (A.succ n))] at hplus
  exact hplus
include P in
theorem terminalReject3165(F N u v T p r:A.α)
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
    ∃x Z head W,A.succ x=r∧leP A Z T∧
      Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))∧
      PrefixSteps3149 A P n T Z W F∧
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
  obtain ⟨origin,W0,ho,hw⟩:=allFailedInduction3157 A P F N u v T p r hg hc hp hr hdouble hfailed hn h1 hroom k hlt
  have hbudget:leP A (A.add origin budget) T:=by
    have h:=roomAdvance3157 A P init k budget origin (A.add origin budget) ho (le_refl A C _)
    rw [hkp] at h
    exact le_trans A C _ _ _ h hroom
  obtain ⟨W0',⟨_,hrank,hprefix,_⟩,hframe⟩:=readyAttach3157 A P F N x u v T origin W0 hg hc hw
    (le_trans A C _ _ _ (add_ge_left A _ _) hbudget)
  have hf:=hfailed x (add_ge_left A _ _) (hlast ▸ lt_self_succ A C x)
  push_neg at hf
  obtain ⟨start,L,hcl,hfail⟩:=hf
  obtain ⟨ep,he,_,hclose,_⟩:=hcl.2
  have hep:A.succ ep=L:=by rw [←scEq3005 A P];exact he
  obtain ⟨bad,⟨B,ep',hb,hep',hclose',hfail'⟩,hno⟩:=firstFailure3125 A P F N x ⟨start,L,ep,hcl,hep,hclose,hfail⟩
  have ht:=le_trans A C _ _ _ (trialRejectBound3165 A P F N u v origin bad B hb hc) hbudget
  obtain ⟨W,hst,hrank',hprefix',hend⟩:=overflowPrefix3165 A P F N x u v T origin W0' bad B ep' hg hb hep' hclose' hfail' hno hc hframe hprefix hn h1 hones ht hrank
  exact ⟨x,_,_,W,hlast,ht,hst,hrank',hprefix',hend⟩
#print axioms trialRejectBound3165
#print axioms terminalReject3165
end ATG.PAResearch.L2781
