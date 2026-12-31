import StaticOut3463
import CountBridge3439
import RebindFrame3455
namespace ATG.PAResearch.ROOT3463
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387
open ATG.PAResearch.A3369 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3425 ATG.PAResearch.A3433 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3455
open scoped Classical
set_option maxHeartbeats 8000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem roundEnterOut(ρ:A.Env)(q b n T i e W F mx k U r out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hr:leP A r mx)(hOutBound:leP A out T)
 (hf:ReboundFrame A P q b n T i (num M 13) (A.succ n) (A.succ mx) mx k U r out W):
 CountFrame A P q b n T (sc M i) (num M 14) (A.succ n) (num M 1) mx mx k U A.zero r out W:=by
 have h:=stillPhysicalOut A P ρ q b n T i e W F out 13 0 2 14 2 2 2 0
   (CountH A A.zero (A.succ mx)) (CountH A (num M 1) mx) (ReboundV A P mx k U r) (CountV A P mx k U A.zero r)
   ctx ht (by decide) (by decide) (by decide) roundTable
   (by simp [ReboundV,CountH,show num M 0=A.zero by rfl])
   (by simpa [CountH,ReboundV,nOneNe A P] using countDelimiter3439 A P mx k U A.zero r hr)
   (by simp [CountH];exact Or.inr (Or.inr ⟨rfl,by rw [numSucc2973 A P 0,scEq3005 A P];rfl⟩))
   (by simp [CountH,nOneNe A P];exact Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩)
   (by intro p hp
       by_cases he:p=A.zero
       · simp [CountH,CountV,ReboundV,widthCell,he]
       · have hn:¬leP A p A.zero:=by intro h;exact he (le_antisymm A C _ _ h (zero_le A C _))
         simp [CountH,CountV,ReboundV,widthCell,he,hn])
   (by intro p hp;constructor
       · intro he;subst p
         simpa [CountH,nOneNe A P] using countDelimiter3439 A P mx k U A.zero r hr
       · intro _;simp [ReboundV,nOneNe A P])
   hOutBound hf
 unfold staticDestV at h
 rw [roundTable.1,if_pos (by decide:14<68)] at h
 exact h
#print axioms roundEnterOut
end ATG.PAResearch.ROOT3463
