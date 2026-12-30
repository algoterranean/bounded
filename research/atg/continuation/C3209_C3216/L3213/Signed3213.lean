import RawSatBridge3205
import WindowInputs3205
import UnaryQ2941
import AssignmentCarry2941
namespace ATG.PAResearch.L3213
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781
open ATG.PAResearch.L3093 ATG.PAResearch.L3205 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixReverse PaperI.PrefixTokens PaperI.ActualDecisionSyntax
open PaperI.NativeSATCode PaperI.NativeFormula PaperI.TerminalFormula ATGPaperIIIV0Arith
set_option maxHeartbeats 10000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "n3" => num M 3
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

-- Exact marked physical width corresponds to the actual internal power interval.
include P in
theorem markedPowerInterval3213(x n p r:A.α)
    (hp:PowGraph A P (twoA A) n p)(hr:PowGraph A P (twoA A) (A.succ n) r)
    (hl:(M).length x=A.succ n):
    leP A p x∧ltP A x r:=
  (markedAssignmentRange2941 A P x n p r hp hr).mp hl
include P in
theorem markedOffset3213(x n p r:A.α)
    (hp:PowGraph A P (twoA A) n p)(hr:PowGraph A P (twoA A) (A.succ n) r)
    (hrp:r=A.add p p)(hl:(M).length x=A.succ n):
    ∃z,ltP A z p∧x=A.add p z:=by
  obtain ⟨hx,hxr⟩:=markedPowerInterval3213 A P x n p r hp hr hl
  obtain ⟨z,hz⟩:=hx
  refine ⟨z,?_,hz.symm⟩
  rw [←hz,hrp] at hxr
  exact add_lt_cancel_left A C z p p hxr

-- Actual firstRecord's free indices, not a replacement record.
include P in
theorem realTerminal3213(F n T Z:A.α)(v:Bool)
    (h:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M codeW Z F) (firstRecord v)):
    UnclockedTerminal2933 A P v codeW F:=by
  refine ⟨T,q,b,n,Z,?_⟩
  apply (formula_local _ (firstRecord_scoped v) _ _).mp h
  all_goals intro i hi <;> interval_cases i <;> rfl

include P in
theorem actualSignedTerminal3213(F:A.α)(hf:legal2933 A P F):
    (UnclockedTerminal2933 A P true codeW F∧NumericSat A P F)∨
    (UnclockedTerminal2933 A P false codeW F∧¬NumericSat A P F):=by
  classical
  obtain ⟨N,hF,_,hg⟩:=(actualGrammar3205 A P F).mp hf.1
  rw [actual_suc A P,numNV3085 A P] at hF
  obtain ⟨u,v,p,r,T,hc,hp,hr,he,hn,h1,hroom⟩:=windowInputs3205 A P F N
  by_cases hs:NumericSat A P F
  · obtain ⟨x,hl,hx⟩:=rawFromActualVal3205 A P F N hF hs
    obtain ⟨z,hzp,hz⟩:=markedOffset3213 A P x (A.mul n3 N) p r hp hr he hl
    rw [hz] at hx
    obtain ⟨Z,V,_,hv⟩:=firstAccept3197 A P F N u v T p r z hg hc hF hp hr he hzp hx hn h1 hroom
    exact Or.inl ⟨realTerminal3213 A P F _ Z V true hv,hs⟩
  · obtain ⟨Z,V,_,hv⟩:=firstReject3197 A P F N u v T p r hg hc hF hp hr he
      (fun x _ _ hx=>hs (actualValFromRaw3205 A P F N x hF hx hg)) hn h1 hroom
    exact Or.inr ⟨realTerminal3213 A P F _ Z V false hv,hs⟩
include P in
theorem actualPhysicalQWindow3213:
    ∀N,∃D U,MarkedUnary2941 A P D U∧leP A (oneA A) D∧
      ∀z,leP A ((M).length z) N→legal2933 A P z→
        ∀w,PhysicalQ2941 A P codeW z D U w:=
  physicalQWindow2941 A P codeW (actualSignedTerminal3213 A P)
#print axioms markedPowerInterval3213
#print axioms markedOffset3213
#print axioms realTerminal3213
#print axioms actualSignedTerminal3213
#print axioms actualPhysicalQWindow3213
end ATG.PAResearch.L3213
