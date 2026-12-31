import FirstRejectLower3301
import Signed3213
import Persistent3293
namespace ATG.PAResearch.L3301
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3093 ATG.PAResearch.L3205 ATG.PAResearch.L3213 ATG.PAResearch.L3277
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269
open ATG.TwoSorted PaperI.PrefixReverse PaperI.PrefixTokens PaperI.ActualDecisionSyntax
open PaperI.NativeSATCode PaperI.NativeFormula PaperI.TerminalFormula ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "n3" => num M 3
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

include P in
theorem exhaustiveRejectLower3301(F:A.α)(hf:legal2933 A P F)(hs:¬NumericSat A P F):
    ∃n p t Z,(M).length F=A.succ n∧PowGraph A P (twoA A) n p∧leP A p t∧
      Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M codeW Z F) (firstRecord false):=by
  obtain ⟨N,hF,_,hg⟩:=(actualGrammar3205 A P F).mp hf.1
  rw [actual_suc A P,numNV3085 A P] at hF
  obtain ⟨u,v,p,r,T,hc,hp,hr,he,hn,h1,hroom⟩:=windowInputs3205 A P F N
  obtain ⟨Z,V,hlower,_,hv⟩:=firstRejectLower3301 A P F N u v T p r hg hc hF hp hr he
    (fun x _ _ hx=>hs (actualValFromRaw3205 A P F N x hF hx hg)) hn h1 hroom
  exact ⟨_,p,Z,V,hF,hp,hlower,hv⟩

include P in
theorem exhaustiveTimeoutLower3301(F n p d T:A.α)
    (hf:legal2933 A P F)(hs:¬NumericSat A P F)(hF:(M).length F=A.succ n)
    (hp:PowGraph A P (twoA A) n p)(hT:PowGraph A P (A.add n (twoA A)) d T)(h:ltP A T p):
    ∀v,¬NumericTerminal A P v codeW F d:=by
  intro v ht
  obtain ⟨n',p',t,Z,hF',hp',hlower,hr⟩:=exhaustiveRejectLower3301 A P F hf hs
  have hn:n'=n:=(C).inj _ _ (hF'.symm.trans hF)
  subst n'
  obtain ⟨x,hx,huniq⟩:=pow_graph_total_unique A P (twoA A) n
  have hpp:p'=p:=(huniq p' hp').trans (huniq p hp).symm
  subst p'
  obtain ⟨q',b',n',t',Z',T',ht',hT',hle⟩:=powerFirst3277 A P v codeW F d ht
  have hW:=prefixFromTrace3269 A P q b n t codeW Z F ((firstRecordExact3229 A P q b n t codeW Z F false).mp hr).1
  have hV:=prefixFromTrace3269 A P q' b' n' t' codeW Z' F ((firstRecordExact3229 A P q' b' n' t' codeW Z' F v).mp ht').1
  obtain ⟨hq,hb⟩:=headerWidthUnique3229 A P q b q' b' codeW Z Z' hW.static hV.static
  have hn:n=n':=(C).inj _ _ (hW.lenF.symm.trans hV.lenF)
  subst q';subst b';subst n'
  obtain ⟨Y,hY,huniqT⟩:=pow_graph_total_unique A P (A.add n (twoA A)) d
  have he:T'=T:=(huniqT T' hT').trans (huniqT T hT).symm
  subst T'
  have htt:ltP A t' t:=lt_le_trans A C _ _ _
    (le_lt_trans A C _ _ _ hle h) hlower
  have hEq: t'=t := (orderedTerminal3269 A P q b n t t' codeW Z Z' F false v (lt_le A _ _ htt) hr ht').1
  exact ((strictPA3085 A P _ _).mpr htt).2 hEq

#print axioms exhaustiveRejectLower3301
#print axioms exhaustiveTimeoutLower3301
end ATG.PAResearch.L3301
