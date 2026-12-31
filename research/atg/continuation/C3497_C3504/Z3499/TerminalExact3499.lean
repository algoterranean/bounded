import TerminalSelected3499
import LastRowBound3499
namespace ATG.PAResearch.Z3499
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269
open ATG.PAResearch.D3444 ATG.PAResearch.D3364 ATG.PAResearch.D3452 ATG.PAResearch.D3468
open ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3443 ATG.PAResearch.ROOT3455
open ATG.TwoSorted PaperI.NativeFormula PaperI.Native PaperI.RankFormula PaperI.TerminalFormula
set_option maxHeartbeats 18000000
set_option maxRecDepth 22000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem terminalSelectedExact3499(q b E R n T i e W F mx K U r len B U0 out
    srcT srcI Z s h sa w0 w1 w2 w3 w4:A.α)(side:Fin 3)(ans:Bool)
 (V:A.α→A.α→A.α)(ctx:CoreCtx3452 A P q b E R n T e W F)
 (hpaid:ltP A (A.succ i) T)
 (hrec:Eval M (stepEnvI M q b (A.add K len) srcT A.zero A.zero) (stringsI M E Z U0) (firstRecord ans))
 (hpred:srcT=A.succ srcI)(hs:ltP A s q)(hsb:(M).bit (stateAtI M q b (A.add K len) srcT srcI s) Z)
 (hh:leP A h (sc M (A.add K len)))(hhb:(M).bit (inputAtI M q b (A.add K len) srcT srcI h) Z)
 (hsa:inputSymbolI M (A.add K len) h sa U0)
 (hr0:readI M q b (A.add K len) srcT srcI (num M 0) w0 Z)
 (hr1:readI M q b (A.add K len) srcT srcI (num M 1) w1 Z)
 (hr2:readI M q b (A.add K len) srcT srcI (num M 2) w2 Z)
 (hr3:readI M q b (A.add K len) srcT srcI (num M 3) w3 Z)
 (hr4:readI M q b (A.add K len) srcT srcI (num M 4) w4 Z)
 (hside:VirtualSide3444 A (A.add K len) h side.val)
 (hr:leP A r mx)(hcat:MarkedConcat3443 A P K len U B U0)
 (hV:∀p,V (num M 1) p=ClearV A P mx K U r len B (num M 1) p)
 (hW:V (num M 0) A.zero=num M 2)
 (hf:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i
    (coreOrdinal3468 A P q (scanRowI M s sa w0 w1 w2 w3 w4) side.val 26 0)
    (A.succ n) W (cursorHeads3468 A A.zero (A.add (A.succ mx) h)) V)
 (hout:leP A out T)(hhot:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i out) W):
 let q':=wrapQ A P q
 let b':=(M).length (A.succ q')
 ∃row h', ∃side':Fin 3, ∃v':Nat,
   (row=A.succ i∨row=A.succ (A.succ i)) ∧
   leP A h' (sc M (A.add K len)) ∧ (M).bit (inputAtI M q b (A.add K len) srcT srcT h') Z∧
   VirtualSide3444 A (A.add K len) h' side'.val∧ v'<3∧goodSide side'.val v'=true∧
   V (num M 1) (A.add (A.succ mx) h')=num M v'∧
   SFrame A P q' b' n T row
     (A.add (num M 67) (clearFindOrd3499 A P q side'.val (recordSign3499 ans).val))
     (A.succ n) W (cursorHeads3468 A (A.succ A.zero) (A.add (A.succ mx) h')) V∧
   (M).bit (sOutLen M q' b' n T row out) W∧
   (∀j,ltP A j out→((M).bit (sOutBit M q' b' n T i j) W↔(M).bit (sOutBit M q' b' n T row j) W)) :=by
 have hrid:=actualScanBound3499 A P q b (A.add K len) srcT srcI Z U0 s h sa w0 w1 w2 w3 w4
   hs hsa hr0 hr1 hr2 hr3 hr4
 exact terminalSelected3499 A P q b E R n T i e W F mx K U r len B U0 out
   srcT srcI Z s h sa w0 w1 w2 w3 w4 side ans V ctx hpaid hrec hpred hs hsb hh hhb hsa
   hr0 hr1 hr2 hr3 hr4 hrid hside hr hcat hV hW hf hout hhot
#print axioms terminalSelectedExact3499
end ATG.PAResearch.Z3499
