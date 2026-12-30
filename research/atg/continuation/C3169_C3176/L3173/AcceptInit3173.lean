import ReadyAdvanceInit3173
import SatisfiedTrial3133
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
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
include P in
theorem acceptPrefix3173(F N x u v T origin W0:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hsat:∀start L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L)→
      RawHitI M (RawWindowCode M (GlobalRawCode M F N) start L) (fun i=>(M).bit i x))
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hready:ReadyInit3173 A P x origin W0 (A.mul three N) T F)
    (ht:leP A (A.add origin (A.succ (τ u v N))) T)
    (hn:leP A (A.mul three N) T)(h1:leP A (oneA A) T):
    let n:=A.mul three N
    let Z:=A.add origin (A.succ (τ u v N))
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true))∧
      Init3173 A P W n T F∧
      PrefixSteps3149 A P n T Z W F∧
      RowFrame3021 A P q b n T x W Z (A.succ n) (num M 66) A.zero A.zero:=by
  dsimp only
  have hroom:=le_trans A C _ _ _ (add_ge_left A _ _) ht
  obtain ⟨W,⟨⟨hst,hrank,hprefix,_⟩,_,hinit⟩,hframes⟩:=readyAttach3173 A P F N x u v T origin W0 hg hc hready hroom
  obtain ⟨hsteps,htail⟩:=satisfiedTrial3133 A P F N x u v T origin W hg hsat hc hframes ht hn h1 hrank
  exact ⟨W,hst,hrank,hinit,appendPrefix3149 A P _ T origin _ W F hprefix hsteps,htail⟩
#print axioms acceptPrefix3173
end ATG.PAResearch.L2781
