import UnitTime3471
namespace ATG.PAResearch.ROOT3471
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3457 ATG.PAResearch.A3465
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem roundUnitCallTimeExact3471(start mx v d K:A.α)
 (hg:A.add (A.succ (A.succ v)) d=A.succ mx):
 roundUnitCallTime A P start mx v d K=
 A.add start (A.add (A.mul mx (num M 2)) (A.add (A.mul K (num M 2)) (A.add (A.mul (A.succ v) (num M 9)) (num M 35)))):=by
 letI : Std.Associative A.add := ⟨add_assoc A C⟩
 letI : Std.Commutative A.add := ⟨add_comm A C⟩
 have htwo(x:A.α):A.mul x (num M 2)=A.add x x:=by
   rw [numSucc2973 A P 1,(C).mulS,numSucc2973 A P 0,(C).mulS,show num M 0=A.zero from rfl,(C).mul0,zero_add A C]
 have h35:num M 35=A.succ (A.succ (A.succ (A.succ (num M 31)))):=by
   rw [←numSucc2973 A P,←numSucc2973 A P,←numSucc2973 A P,←numSucc2973 A P]
 unfold roundUnitCallTime
 rw [unitCallTimeExact3471 A P,roundPutTimeExact3471 A P _ _ _ _ _ hg,htwo,htwo,h35]
 simp only [succ_add A C,(C).addS]
 ac_rfl
#print axioms roundUnitCallTimeExact3471
end ATG.PAResearch.ROOT3471
