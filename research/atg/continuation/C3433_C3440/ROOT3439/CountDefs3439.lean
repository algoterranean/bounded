import RoundDefs3439
namespace ATG.PAResearch.ROOT3439
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.ROOT3431
open scoped Classical
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "M" => actual_PA_words A P
noncomputable def CountH(h0 h1 j:A.α):A.α:=if j=A.zero then h0 else h1
noncomputable def CountV(mx k F c r j p:A.α):A.α:=
 if j=A.zero then widthCell A P c p
 else if p≠A.zero∧leP A p r then A.zero else QV A P mx k (oneA A) F j p
-- c = number of scratch strokes; r = consumed positive metadata slots.
-- out = actual output length; output-bit contents are not asserted here.
def CountFrame(q b n T row s ip h0 h1 mx k F c r out W:A.α):Prop:=
 SFrame A P q b n T row s ip W (CountH A h0 h1) (CountV A P mx k F c r)∧
 (M).bit (sOutLen M q b n T row out) W
end ATG.PAResearch.ROOT3439
