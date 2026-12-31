import AppendDefs3447
namespace ATG.PAResearch.ROOT3455
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "M" => actual_PA_words A P
noncomputable def ClearV(mx k F r a B j p:A.α):A.α:=
 if j=A.zero then A.zero else AppendV A P mx k F A.zero r a B (oneA A) j p
def ClearFrame(q b n T row s ip h mx k F r a B out W:A.α):Prop:=
 SFrame A P q b n T row s ip W (CountH A A.zero h) (ClearV A P mx k F r a B)∧
 (M).bit (sOutLen M q b n T row out) W
end ATG.PAResearch.ROOT3455
