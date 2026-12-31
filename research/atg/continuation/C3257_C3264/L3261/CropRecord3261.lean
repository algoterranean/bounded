import CropStep3261
import FirstRecord3229
import PrefixFormula3253
namespace ATG.PAResearch.L3261
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem cropRecord3261(q b n T Z e U F:A.α)(v:Bool)
    (hZ:leP A Z T)(hpos:ltP A A.zero Z)
    (hGood:PrefixGood3253 A P q b n T T e U F)
    (hlive:∀i,ltP A i Z→¬(M).bit (stateAtI M q b n T i q) U∧¬(M).bit (stateAtI M q b n T i (sc M q)) U)
    (hflag:(M).bit (stateAtI M q b n T Z (if v then q else sc M q)) U):
    ∃V,Eval M (stepEnvI M q b n Z A.zero A.zero) (stringsI M e V F) (firstRecord v)∧
      CropAgreement3261 A P q b n T Z U V:=by
  obtain ⟨V,hlenV,hstatic,hcrop⟩:=cropGrid3261 A P q b n T Z e U hGood.static
  have shape(i:A.α)(hi:leP A i Z):shapeI2997 M q b n T i U:=hGood.shape i (le_trans A C _ _ _ hi hZ)
  have hinitV:=cropInit3261 A P q b n T Z U V e F hcrop hZ hGood.init
  have hprefixV(i:A.α)(hi:ltP A i Z):Eval M (stepEnvI M q b n Z i A.zero) (stringsI M e V F) (dynStep .decision (free 4) 0):=by
    have hi':leP A (sc M i) Z:=by rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hi
    exact cropStep3261 A P q b n T Z i e F U V hcrop hi hZ (shape i (lt_le A _ _ hi)) (shape _ hi')
      (hlive i hi) (hGood.step i (lt_le_trans A C _ _ _ hi hZ))
  have hshapeV(i:A.α)(hi:leP A i Z):shapeI2997 M q b n Z i V:=cropShape3261 A P q b n T Z U V i hcrop hi hZ (shape i hi)
  have hliveV(i:A.α)(hi:ltP A i Z):¬(M).bit (stateAtI M q b n Z i q) V∧¬(M).bit (stateAtI M q b n Z i (sc M q)) V:=
    (cropLive3261 A P q b n T Z U V i hcrop (lt_le A _ _ hi)).mp (hlive i hi)
  have hstate:leP A (if v then q else sc M q) (sc M q):=by
    cases v
    · exact le_refl A C _
    · rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)
  have hflagV:=(hcrop.state Z _ (le_refl A C _) hstate).mp hflag
  have hmarkV:=actual_last_bit A P V _ hlenV
  refine ⟨V,(firstRecordExact3229 A P q b n Z e V F v).mpr ⟨⟨?_,?_⟩,⟨hpos,hliveV⟩,hflagV⟩,hcrop⟩
  · exact (formula_local _ (staticFormula_scoped .decision)
      (n:=stepEnvI M q b n Z A.zero A.zero) (n':=fun i=>if i=0 then q else b)
      (s:=stringsI M e V F) (s':=fun i=>if i=0 then e else V)
      (by intro j hj;interval_cases j<;>rfl) (by intro j hj;interval_cases j<;>rfl)).mpr hstatic
  · exact (bodyExact3229 A P q b n Z e V F).mpr ⟨hGood.lenF,hGood.markF,hlenV,hmarkV,hinitV,hshapeV,hprefixV⟩
#print axioms cropRecord3261
end ATG.PAResearch.L3261
