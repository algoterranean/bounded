import CountDefs3439
namespace ATG.PAResearch.ROOT3447
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439
open scoped Classical
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "M" => actual_PA_words A P
def appendBase3447(mx k:A.α):A.α:=A.add (queryBase3431 A mx) k
def appendRange3447(mx k a p:A.α):Prop:=
 ∃i,ltP A i a∧p=A.add (appendBase3447 A mx k) i
def appendHit3447(mx k a B p:A.α):Prop:=
 ∃i,ltP A i a∧p=A.add (appendBase3447 A mx k) i∧(M).bit i B
noncomputable def AppendV(mx k F c r a B sealed j p:A.α):A.α:=
 if j=A.zero then widthCell A P c p
 else if sealed=oneA A∧p=A.add (appendBase3447 A mx k) a then num M 2
 else if appendHit3447 A P mx k a B p then num M 1
 else if appendRange3447 A mx k a p then A.zero
 else CountV A P mx k F c r j p
def AppendFrame(q b n T row s ip h0 h1 mx k F c r a B sealed out W:A.α):Prop:=
 SFrame A P q b n T row s ip W (CountH A h0 h1) (AppendV A P mx k F c r a B sealed)∧
 (M).bit (sOutLen M q b n T row out) W
end ATG.PAResearch.ROOT3447
