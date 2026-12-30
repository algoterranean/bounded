import CropStep3197
import RecordExact3189
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode PaperI.TerminalFormula
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord
include P in
theorem cropRecord3197(n T Z U F:A.α)(v:Bool)
    (hZ:leP A Z T)(hpos:ltP A A.zero Z)
    (hrank0:∀j:Nat,j<476→((M).bit (num M j) U↔nativeRankMarked2981.getD j false=true))
    (hlen:(M).length F=A.succ n)
    (hinit:Init3173 A P U n T F)
    (hprefix:PrefixSteps3149 A P n T Z U F)
    (hgood:GoodPrefix3181 A P n T Z U)
    (hshape:shapeI2997 M q b n T Z U)
    (hflag:(M).bit (stateAtI M q b n T Z (if v then q else sc M q)) U):
    ∃V,Eval M (stepEnvI M q b n Z A.zero A.zero) (stringsI M codeW V F) (firstRecord v)∧
      CropAgreement3197 A P n T Z U V:=by
  obtain ⟨V,hlenV,hrank,hstatic,hcrop⟩:=cropGrid3197 A P n T Z U hrank0
  have shape(i:A.α)(hi:leP A i Z):shapeI2997 M q b n T i U:=by
    rcases (le_lt_or_eq A C _ _).mp hi with hlt|he
    · exact (hgood i hlt).1
    · exact he.symm ▸ hshape
  have hinitV:=cropInit3197 A P n T Z U V F hcrop hZ hinit
  have hprefixV:PrefixSteps3149 A P n Z Z V F:=by
    intro i hi
    have hi':leP A (sc M i) Z:=by rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hi
    exact cropStep3197 A P n T Z i F U V hcrop hi hZ (shape i (lt_le A _ _ hi)) (shape _ hi')
      (hgood i hi).2 (hprefix i hi)
  have hshapeV(i:A.α)(hi:leP A i Z):shapeI2997 M q b n Z i V:=cropShape3197 A P n T Z U V i hcrop hi hZ (shape i hi)
  have hliveV(i:A.α)(hi:ltP A i Z):LiveRow3181 A P n Z i V:=(cropLive3197 A P n T Z U V i hcrop (lt_le A _ _ hi)).mp (hgood i hi).2
  have hstate:leP A (if v then q else sc M q) (sc M q):=by
    cases v
    · exact le_refl A C _
    · rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)
  have hflagV:=(hcrop.state Z _ (le_refl A C _) hstate).mp hflag
  have hmarkF:=actual_last_bit A P F n hlen
  have hmarkV:=actual_last_bit A P V _ hlenV
  refine ⟨V,?_,hcrop⟩
  exact (recordExact3189 A P n Z V F v).mpr ⟨hstatic,⟨hlen,hmarkF,hlenV,hmarkV,hinitV,hshapeV,hprefixV⟩,⟨hpos,hliveV⟩,hflagV⟩
#print axioms cropRecord3197
end ATG.PAResearch.L2781
