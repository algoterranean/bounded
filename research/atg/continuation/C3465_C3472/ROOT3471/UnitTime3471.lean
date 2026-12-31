import UnitCall3465
import SealCallPrefix3471
import RoundTime3471
import UnitAppendTime3471
namespace ATG.PAResearch.ROOT3471
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3457 ATG.PAResearch.A3465 ATG.PAResearch.ROOT3463
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem unitCallTimeExact3471(start v K:A.α):
 unitCallTime A P start v K=
 A.add start (A.add K (A.add (A.mul (A.succ v) (num M 9)) (num M 31))):=by
 letI : Std.Associative A.add := ⟨add_assoc A C⟩
 letI : Std.Commutative A.add := ⟨add_comm A C⟩
 let c:=A.succ v
 have h9:A.mul c (num M 9)=A.add (A.mul c (num M 5)) (A.add c (A.mul c (num M 3))):=by
   have h9:num M 9=A.add (num M 5) (num M 4):=numAdd2973 A P 5 4
   rw [h9,mul_add A C,numSucc2973 A P 3,(C).mulS,add_comm A C (A.mul c (num M 3)) c]
 have h31:num M 31=A.succ (A.succ (A.succ (A.succ (A.add (num M 15) (A.add (num M 6) (num M 6)))))):=by
   rw [←numAdd2973 A P,←numAdd2973 A P,←numSucc2973 A P,←numSucc2973 A P,←numSucc2973 A P,←numSucc2973 A P]
 unfold unitCallTime
 rw [sealCallTimeExact3471 A P,unitAppendTimeExact3471 A P]
 unfold sealCallElapsed3471 strokeOffset
 rw [show A.succ v=c from rfl,h9,h31]
 rw [numSucc2973 A P 5]
 simp only [succ_add A C,(C).addS]
 ac_rfl

#print axioms unitCallTimeExact3471
end ATG.PAResearch.ROOT3471
