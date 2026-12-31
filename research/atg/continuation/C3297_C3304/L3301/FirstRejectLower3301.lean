import NativeFirst3197
import TerminalAcceptGood3189
import RejectLower3301
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L3093 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode PaperI.TerminalFormula
open PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "three" => num M 3
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

include P in
theorem firstRejectLower3301(F N u v T p r:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hlen:(M).length F=A.succ (A.mul three N))
    (hp:PowGraph A P (twoA A) (A.mul three N) p)
    (hr:PowGraph A P (twoA A) (A.succ (A.mul three N)) r)
    (hdouble:r=A.add p p)
    (hfailed:∀x,leP A p x→ltP A x r→¬∀start L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L)→
      RawHitI M (RawWindowCode M (GlobalRawCode M F N) start L) (fun i=>(M).bit i x))
    (hn:leP A (A.mul three N) T)(h1:leP A (oneA A) T)
    (hroom:leP A (A.add (parserStart3085 A (A.mul three N)) (A.mul (trialBudget3157 A P N u v) p)) T):
    ∃Z V,leP A p Z∧leP A Z T∧Eval M (stepEnvI M q b (A.mul three N) Z A.zero A.zero) (stringsI M codeW V F) (firstRecord false):=by
  obtain ⟨x,Z,head,U,_,hpZ,hZT,_,hrank,hinit,hprefix,hgood,hshape,hbit,_⟩:=terminalRejectLower3301 A P F N u v T p r hg hc hp hr hdouble hfailed hn h1 hroom
  obtain ⟨V,hv,_⟩:=cropRecord3197 A P _ T Z U F false hZT
    (terminalPos3197 A P _ T Z U F false hinit hshape hbit) hrank hlen hinit hprefix hgood hshape hbit
  exact ⟨Z,V,hpZ,hZT,hv⟩
#print axioms firstRejectLower3301
end ATG.PAResearch.L2781
