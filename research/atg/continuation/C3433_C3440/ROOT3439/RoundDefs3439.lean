import QDefs3431
namespace ATG.PAResearch.ROOT3439
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.ROOT3431
open scoped Classical
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "M" => actual_PA_words A P
noncomputable def RoundH(h j:A.α):A.α:=if j=A.zero then num M 1 else h
noncomputable def RoundV(mx k F j p:A.α):A.α:=
  if j=A.zero then (if p=A.zero then num M 2 else A.zero)
  else QV A P mx k (oneA A) F j p
def RoundFrame(q b n T row s ip h mx k F W:A.α):Prop:=
 SFrame A P q b n T row s ip W (RoundH A P h) (RoundV A P mx k F)∧
 (M).bit (sOutLen M q b n T row A.zero) W
end ATG.PAResearch.ROOT3439
