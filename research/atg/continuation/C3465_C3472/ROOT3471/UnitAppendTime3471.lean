import UnitAppend3465
import SealCallPrefix3471
import RoundTime3471
namespace ATG.PAResearch.ROOT3471
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3457 ATG.PAResearch.A3465 ATG.PAResearch.ROOT3463
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem unitAppendTimeExact3471(start c:A.α):
 unitAppendTime A P start c=A.add start (A.add (A.mul c (num M 5)) (num M 15)):=by
 letI : Std.Associative A.add := ⟨add_assoc A C⟩
 letI : Std.Commutative A.add := ⟨add_comm A C⟩
 have hmul:A.mul c (num M 5)=A.add (A.mul c (num M 4)) c:=by rw [numSucc2973 A P 4,(C).mulS]
 have h15:num M 15=A.succ (A.succ (A.succ (A.add (num M 6) (num M 6)))):=by
   rw [←numAdd2973 A P,←numSucc2973 A P,←numSucc2973 A P,←numSucc2973 A P]
 unfold unitAppendTime unitSuffixStart unitStrokeEnd unitStrokeStart unitOpenTime strokeRow
 rw [hmul,h15]
 simp only [succ_add A C,(C).addS]
 ac_rfl
#print axioms unitAppendTimeExact3471
end ATG.PAResearch.ROOT3471
