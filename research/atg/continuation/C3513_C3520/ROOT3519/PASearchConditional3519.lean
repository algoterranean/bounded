import CompiledPolynomial3519
import GrammarTotalWidth3427
import Outcome3277
import Success3428
namespace ATG.PAResearch.ROOT3519
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2573
open ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3277 ATG.PAResearch.L3321
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.ROOT3511 ATG.PAResearch.ROOT3479
open ATG.PAResearch.A3377 ATG.PAResearch.Z3427 ATG.PAResearch.D3428
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
open Arithmetic (feval)
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "pw" => powRun A P

-- One uniform actual positive-search code and internal polynomial degree
-- in ANY PA model of the ordinary SAT total-decision sentence. This
-- uses the exact historical marked CNF/physical receipt; the named
-- nonempty branch is explicit. Not yet the fixed universal O theorem.
include P in
theorem PAtoNamedSearchConditional3519(ρ:A.Env)(hD:feval A ρ PA_TDec)(provider:WholeProvider3519 A P):
 ∃q b e d,leP A (oneA A) d∧∀F N,
   @RawHead3331 M F N→ltP A A.zero N→GlobalRawGrammar M (GlobalRawCode M F N) N→
   (∃name,Name3331 (GlobalRawCode M F N) name)→NumericSat A P F→
   ∃cap Z V w,MaxName3331 (GlobalRawCode M F N) cap∧ltP A A.zero Z∧
     leP A Z (pw (A.add (A.mul (nv M 3) N) (num M 2)) d)∧
     feval E (receiptEnv3428 A q b (A.mul (nv M 3) N) Z e V F (A.succ cap) w) positiveSearchReceiptD3428:=by
 obtain ⟨src,degree,_,hvalid,hsolve⟩:=(numericD_exact A P ρ).mp hD
 obtain ⟨q0,b0,R0,hsrc⟩:=(validStatic3277 A P src).mp hvalid
 obtain ⟨e,hE⟩:=compiledPolynomial3519 A P q0 b0 src R0 degree hsrc hsolve provider
 obtain ⟨b',e',hMax⟩:=compiledGrammarNonemptyWidth3427 A P q0 b0 src R0 hsrc
 refine ⟨wrapQ A P q0,(M).length (A.succ (wrapQ A P q0)),e,wholeExponent3519 A P degree,?_,?_⟩
 · unfold wholeExponent3519
   rw [show oneA A=num M 1 from (zero_add A C _).symm]
   exact le_trans A C _ _ _ (numMono2965 A P 1 8 (by decide)) (add_ge_left A _ _)
 · intro F N hF hN hg hn hsat
   obtain ⟨cap,W,row,hcap,_,_,_,_⟩:=hMax N F hF hg hn
   obtain ⟨Z,V,w,hZ,hpaid,hrec⟩:=hE F N cap hF hN hg hcap hsat
   exact ⟨cap,Z,V,w,hcap,hZ,hpaid,hrec⟩

#print axioms PAtoNamedSearchConditional3519
end ATG.PAResearch.ROOT3519
