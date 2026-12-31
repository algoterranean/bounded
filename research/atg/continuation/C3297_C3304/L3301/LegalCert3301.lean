import Signed3213
import Persistent3293
namespace ATG.PAResearch.L3301
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3213 ATG.PAResearch.L3277 ATG.PAResearch.L3293
open PaperI.NativeSATCode
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "codeW" => embedWord2973 A nativeWord
include P in
theorem reservedLegalTotal3301(F:A.α)(hf:legal2933 A P F):
    ∃d,leP A (oneA A) d∧Good3293 A P codeW d F:=by
  rcases actualSignedTerminal3213 A P F hf with ⟨hy,hs⟩|⟨hn,hs⟩
  · obtain ⟨d,hd,ht⟩:=unclockedToClocked2933 A P true codeW F hy
    exact ⟨d,hd,Or.inl ⟨ht,hs⟩⟩
  · obtain ⟨d,hd,ht⟩:=unclockedToClocked2933 A P false codeW F hn
    exact ⟨d,hd,Or.inr ⟨ht,hs⟩⟩

include P in
theorem reservedLegalSound3301(F:A.α)(hf:legal2933 A P F):
    ∀d,¬Wrong3293 A P codeW d F:=by
  obtain ⟨d,_,hg⟩:=reservedLegalTotal3301 A P F hf
  intro D hw
  exact permanentWrong3293 A P codeW D F hw d hg

#print axioms reservedLegalTotal3301
#print axioms reservedLegalSound3301
end ATG.PAResearch.L3301
