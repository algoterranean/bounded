import ReplayCert3305
namespace ATG.PAResearch.L3305
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3301
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode PaperI.TerminalFormula
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord
include P in
theorem allRejectReceiptsFloor3305(F n t Z p:A.α)(hf:legal2933 A P F)
    (h:ReservedReceipt3305 A P false F n t Z)(hp:PowGraph A P (twoA A) n p):
    leP A p ((M).length Z):=by
  obtain ⟨n',p',t',Z',hF,hp',hlow,hr⟩:=exhaustiveRejectLower3301 A P F hf (receiptRejectSound3305 A P F n t Z hf h)
  have hW:=prefixFromTrace3269 A P q b n t codeW Z F ((firstRecordExact3229 A P q b n t codeW Z F false).mp h).1
  have hn:n'=n:=(C).inj _ _ (hF.symm.trans hW.lenF)
  subst n'
  obtain ⟨x,hx,hu⟩:=pow_graph_total_unique A P (twoA A) n
  have he:p'=p:=(hu p' hp').trans (hu p hp).symm
  subst p'
  have ht:t'=t:=by
    rcases le_total A C t' t with hle|hle
    · exact (orderedTerminal3269 A P q b n t t' codeW Z Z' F false false hle h hr).1
    · exact (orderedTerminal3269 A P q b n t' t codeW Z' Z F false false hle hr h).1.symm
  exact le_trans A C _ _ _ (ht ▸ hlow) (receiptElapsedPaid3305 A P false F n t Z h)
#print axioms allRejectReceiptsFloor3305
end ATG.PAResearch.L3305
