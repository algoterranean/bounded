import CropGrid3261
import Horizon3189
namespace ATG.PAResearch.L3261
open ATG.PAResearch.L2781 ATG.PAResearch.L3229
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem cropPair3261(q b n T Z U V i j p a:A.α)(h:CropAgreement3261 A P q b n T Z U V)
    (hi:leP A i Z)(hj:ltP A j (num M 5))(hp:leP A p Z):
    pairAtI M U (cellAtI M q b n T i j p) a↔pairAtI M V (cellAtI M q b n Z i j p) a:=by
  obtain ⟨hh,hl⟩:=h.cell i j p hi hj hp
  unfold pairAtI
  rw [hh,hl]
include P in
theorem cropShape3261(q b n T Z U V i:A.α)(h:CropAgreement3261 A P q b n T Z U V)
    (hi:leP A i Z)(hZ:leP A Z T)(hs:shapeI2997 M q b n T i U):
    shapeI2997 M q b n Z i V:=by
  obtain ⟨⟨s,hsl,hsb⟩,⟨a,hal,hab⟩,hwork⟩:=hs
  refine ⟨⟨s,hsl,fun j hj=>(h.state i j hi hj).symm.trans (hsb j hj)⟩,
    ⟨a,hal,fun j hj=>(h.input i j hi hj).symm.trans (hab j hj)⟩,?_⟩
  intro j hj hjlt
  have hj':ltP A j (num M 5):=(strictPA3085 A P _ _).mp hjlt
  obtain ⟨⟨p,hpi,hpT,hhead⟩,hc⟩:=hwork j hj hjlt
  refine ⟨⟨p,hpi,le_trans A C _ _ _ hpi hi,?_⟩,?_⟩
  · intro r hr
    exact (h.head i j r hi hj' hr).symm.trans (hhead r (le_trans A C _ _ _ hr hZ))
  · intro r hr
    obtain ⟨a,ha,hab⟩:=hc r (le_trans A C _ _ _ hr hZ)
    exact ⟨a,ha,(cropPair3261 A P q b n T Z U V i j r a h hi hj' hr).mp hab⟩
include P in
theorem cropLive3261(q b n T Z U V i:A.α)(h:CropAgreement3261 A P q b n T Z U V)(hi:leP A i Z):
    (¬(M).bit (stateAtI M q b n T i q) U∧¬(M).bit (stateAtI M q b n T i (sc M q)) U)↔(¬(M).bit (stateAtI M q b n Z i q) V∧¬(M).bit (stateAtI M q b n Z i (sc M q)) V):=by
  have hq:leP A q (sc M q):=by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)
  exact and_congr (not_congr (h.state i q hi hq)) (not_congr (h.state i (sc M q) hi (le_refl A C _)))
include P in
theorem cropInit3261(q b n T Z U V e F:A.α)(h:CropAgreement3261 A P q b n T Z U V)(hZ:leP A Z T)
    (hi:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e U F) (dynInitial .decision 0)):
    Eval M (stepEnvI M q b n Z A.zero A.zero) (stringsI M e V F) (dynInitial .decision 0):=by
  change Eval M (stepEnvI M q b n T (M).zero (M).zero) (stringsI M e U F) (dynInitial .decision 0) at hi
  change Eval M (stepEnvI M q b n Z (M).zero (M).zero) (stringsI M e V F) (dynInitial .decision 0)
  rw [initialExact3029] at hi ⊢
  obtain ⟨hst,hin,hw⟩:=hi
  refine ⟨(h.state _ _ (zero_le A C _) (zero_le A C _)).mp hst,
    (h.input _ _ (zero_le A C _) (zero_le A C _)).mp hin,?_⟩
  intro j hj hjlt
  have hj':ltP A j (num M 5):=(strictPA3085 A P _ _).mp hjlt
  obtain ⟨hh,hc⟩:=hw j hj hjlt
  exact ⟨(h.head _ _ _ (zero_le A C _) hj' (zero_le A C _)).mp hh,
    fun p hp=>(cropPair3261 A P q b n T Z U V _ _ _ _ h (zero_le A C _) hj' hp).mp (hc p (le_trans A C _ _ _ hp hZ))⟩
#print axioms cropPair3261
#print axioms cropShape3261
#print axioms cropLive3261
#print axioms cropInit3261
end ATG.PAResearch.L3261
