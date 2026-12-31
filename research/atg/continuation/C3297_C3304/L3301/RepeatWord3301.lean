import RawSatBridge3205
import ExhaustiveLower3301
namespace ATG.PAResearch.L3301
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open Arithmetic (feval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
def repeatEmptyBit3301:DFormula:=
  .ex (.eq (.var 1) (.add (.mul (nTerm3101 6) (.var 0)) (nTerm3101 5)))
include P in
theorem repeatEmptyBitExact3301(i:A.α)(ρ:A.Env):
    feval E (push i ρ) repeatEmptyBit3301↔
      ∃k,i=A.add (A.mul (num M 6) k) (num M 5):=by
  unfold repeatEmptyBit3301
  change (∃k,i=A.add (A.mul (Arithmetic.teval E (push k (push i ρ)) (nTerm3101 6)) k)
    (Arithmetic.teval E (push k (push i ρ)) (nTerm3101 5)))↔_
  simp only [nTermEval3101 A P]
  rfl
include P in
theorem repeatedEmptyWord3301(m:A.α):
    ∃F,(M).length F=A.succ (A.mul (num M 6) m)∧
      (M).bit (A.mul (num M 6) m) F∧
      ∀i,ltP A i (A.mul (num M 6) m)→
        ((M).bit i F↔∃k,i=A.add (A.mul (num M 6) k) (num M 5)):=by
  obtain ⟨F,hlen,hbits,hmark⟩:=actual_marked_comprehension A P repeatEmptyBit3301 (A.mul (num M 6) m) (fun _=>A.zero)
  exact ⟨F,hlen,hmark,fun i hi=>(hbits i hi).trans (repeatEmptyBitExact3301 A P i _)⟩
#print axioms repeatEmptyBitExact3301
#print axioms repeatedEmptyWord3301
end ATG.PAResearch.L3301
