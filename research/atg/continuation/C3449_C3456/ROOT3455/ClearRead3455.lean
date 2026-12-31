import ClearCells3455
namespace ATG.PAResearch.ROOT3455
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3425 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447
open scoped Classical
set_option maxHeartbeats 8000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "M" => actual_PA_words A P
local notation "C" => core_of_literal_PA A P
include P in
theorem clearMergedData3455(mx k F r a B i:A.α)(hr:leP A r mx)(hi:ltP A i (A.add k a)):
 let v:=ClearV A P mx k F r a B (num M 1) (A.add (queryBase3431 A mx) i)
 v=A.zero∨v=num M 1:=by
 dsimp
 by_cases hk:ltP A i k
 · rw [clearQueryData3455 A P _ _ _ _ _ _ _ hk hr]
   split_ifs <;> simp
 · obtain ⟨j,hj⟩:=not_lt_le A C _ _ hk
   have hjlt:ltP A j a:=by
     rw [←hj] at hi
     rcases hi with ⟨d,hd⟩
     exact ⟨d,add_cancel_left A C _ _ k (by rwa [add_assoc A C] at hd)⟩
   rw [←hj,←add_assoc A C]
   change (ClearV A P mx k F r a B (num M 1) (A.add (appendBase3447 A mx k) j)=A.zero∨ClearV A P mx k F r a B (num M 1) (A.add (appendBase3447 A mx k) j)=num M 1)
   rw [clearAppendedData3455 A P _ _ _ _ _ _ _ hjlt]
   split_ifs <;> simp
include P in
theorem clearBackRead3455(mx k F r a B i:A.α)(hr:leP A r mx)(hi:ltP A i (A.add k a)):
 let v:=ClearV A P mx k F r a B (num M 1) (A.add (A.succ mx) (A.succ i))
 v=A.zero∨v=num M 1:=by
 have hp:A.add (A.succ mx) (A.succ i)=A.add (queryBase3431 A mx) i:=by
   rw [queryBase3431,(C).addS,succ_add A C]
   simp only [succ_add A C]
 simpa [hp] using clearMergedData3455 A P mx k F r a B i hr hi
#print axioms clearMergedData3455
#print axioms clearBackRead3455
end ATG.PAResearch.ROOT3455
