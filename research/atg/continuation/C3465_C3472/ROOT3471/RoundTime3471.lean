import RoundWalk3457
namespace ATG.PAResearch.ROOT3471
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3457
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem roundGap3471(mx r d:A.α)(hg:A.add (A.succ (A.succ r)) d=A.succ mx):
 A.succ (A.add r d)=mx:=by
 rw [succ_add A C,succ_add A C] at hg
 exact (C).inj _ _ hg
include P in
theorem roundPutTimeExact3471(start mx r d K:A.α)
 (hg:A.add (A.succ (A.succ r)) d=A.succ mx):
 roundPutTime A start mx r d K=
 A.succ (A.succ (A.succ (A.succ (A.add (A.add start mx) (A.add mx K))))):=by
 have he:=roundGap3471 A P mx r d hg
 unfold roundPutTime roundWalkStart nextRoundTime roundCountStart
 rw [←he]
 simp only [succ_add A C,(C).addS,add_assoc A C]
#print axioms roundGap3471
#print axioms roundPutTimeExact3471
end ATG.PAResearch.ROOT3471
