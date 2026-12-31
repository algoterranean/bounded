import EndMarker3409
namespace ATG.PAResearch.ROOT3431
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open scoped Classical
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "M" => actual_PA_words A P
def queryBase3431(mx:A.α):A.α:=A.succ (A.succ mx)
def copyHit3431(mx k F p:A.α):Prop:=
  ∃i,ltP A i k∧p=A.add (queryBase3431 A mx) i∧(M).bit i F
-- Physical query tape prefix; sealed is the numeric flag 0 or one.
noncomputable def QV(mx k sealed F j p:A.α):A.α:=
  if j=A.zero then A.zero else
  if sealed=oneA A∧p=A.add (queryBase3431 A mx) k then num M 2
  else if copyHit3431 A P mx k F p then num M 1 else markedV A P mx j p
def QFrame(q b n T row s ip h mx k sealed F W:A.α):Prop:=
  SFrame A P q b n T row s ip W (scanH A h) (QV A P mx k sealed F)∧
  (M).bit (sOutLen M q b n T row A.zero) W
end ATG.PAResearch.ROOT3431
