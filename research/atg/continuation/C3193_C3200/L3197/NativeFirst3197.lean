import CropRecord3197
import TerminalAcceptGood3189
import TerminalRejectGood3189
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
theorem terminalPos3197(n T Z U F:A.α)(v:Bool)(hi:Init3173 A P U n T F)
    (hs:shapeI2997 M q b n T Z U)(hb:(M).bit (stateAtI M q b n T Z (if v then q else sc M q)) U):ltP A A.zero Z:=by
  rcases zero_or_pos A C Z with he|hp
  · subst Z
    unfold Init3173 at hi
    change Eval M (stepEnvI M q b n T (M).zero (M).zero) (stringsI M codeW U F) (dynInitial .decision 0) at hi
    rw [initialExact3029] at hi
    obtain ⟨s,hs,hh⟩:=hs.1
    have hzero:A.zero=s:=(hh A.zero (zero_le A C _)).mp hi.1
    have hbnd:leP A (if v then q else sc M q) (sc M q):=by
      cases v
      · exact le_refl A C _
      · rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)
    have he: (if v then q else sc M q)=A.zero:=((hh _ hbnd).mp hb).trans hzero.symm
    cases v
    · rw [scEq3005 A P] at he;exact False.elim ((C).noZero _ he)
    · have hpos:ltP A A.zero q:=by rw [numSucc2973 A P 65];exact succ_pos A C _
      exact False.elim (ATG.PAResearch.L2525.lt_irrefl A C _ (he ▸ hpos))
  · exact hp

include P in
theorem firstAccept3197(F N u v T p r z:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hlen:(M).length F=A.succ (A.mul three N))
    (hp:PowGraph A P (twoA A) (A.mul three N) p)
    (hr:PowGraph A P (twoA A) (A.succ (A.mul three N)) r)
    (hdouble:r=A.add p p)(hz:ltP A z p)(hsat:RawSat3165 A P F N (A.add p z))
    (hn:leP A (A.mul three N) T)(h1:leP A (oneA A) T)
    (hroom:leP A (A.add (parserStart3085 A (A.mul three N)) (A.mul (trialBudget3157 A P N u v) p)) T):
    ∃Z V,leP A Z T∧Eval M (stepEnvI M q b (A.mul three N) Z A.zero A.zero) (stringsI M codeW V F) (firstRecord true):=by
  obtain ⟨k,Z,U,_,_,hZT,_,hrank,hinit,hprefix,hgood,hshape,hbit,_⟩:=terminalAccept3189 A P F N u v T p r z hg hc hp hr hdouble hz hsat hn h1 hroom
  obtain ⟨V,hv,_⟩:=cropRecord3197 A P _ T Z U F true hZT
    (terminalPos3197 A P _ T Z U F true hinit hshape hbit) hrank hlen hinit hprefix hgood hshape hbit
  exact ⟨Z,V,hZT,hv⟩

include P in
theorem firstReject3197(F N u v T p r:A.α)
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
    ∃Z V,leP A Z T∧Eval M (stepEnvI M q b (A.mul three N) Z A.zero A.zero) (stringsI M codeW V F) (firstRecord false):=by
  obtain ⟨x,Z,head,U,_,hZT,_,hrank,hinit,hprefix,hgood,hshape,hbit,_⟩:=terminalReject3189 A P F N u v T p r hg hc hp hr hdouble hfailed hn h1 hroom
  obtain ⟨V,hv,_⟩:=cropRecord3197 A P _ T Z U F false hZT
    (terminalPos3197 A P _ T Z U F false hinit hshape hbit) hrank hlen hinit hprefix hgood hshape hbit
  exact ⟨Z,V,hZT,hv⟩
#print axioms terminalPos3197
#print axioms firstAccept3197
#print axioms firstReject3197
end ATG.PAResearch.L2781
