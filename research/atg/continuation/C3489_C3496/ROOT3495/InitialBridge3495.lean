import GrammarHorizon3443
import RebindFrame3455
namespace ATG.PAResearch.ROOT3495
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3409
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3455
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem baseQueryCells3495(mx k F j p:A.α):
 QV A P mx k (oneA A) F j p=ReboundV A P mx k F A.zero j p:=by
 classical
 by_cases hj:j=A.zero
 · simp [QV,ReboundV,hj]
 · have hp:¬(p≠A.zero∧leP A p A.zero):=by
     rintro ⟨h,hle⟩
     exact h (le_antisymm A C _ _ hle (zero_le A C _))
   simp only [ReboundV,if_neg hj,CountV,if_neg hp]

-- Actual state13 obtained by the grammar setup is exactly the first
-- arbitrary-round ReboundFrame (metadata consumed zero, output zero).
include P in
theorem initialRebound3495(q b n T row mx F W:A.α)
 (hf:QFrame A P q b n T row (num M 13) (A.succ n) (A.succ mx) mx n (oneA A) F W):
 ReboundFrame A P q b n T row (num M 13) (A.succ n) (A.succ mx) mx n F A.zero A.zero W:=by
 have hh:scanH A (A.succ mx)=CountH A A.zero (A.succ mx):=rfl
 have hv:QV A P mx n (oneA A) F=ReboundV A P mx n F A.zero:=by
   funext j p;exact baseQueryCells3495 A P mx n F j p
 unfold QFrame at hf
 unfold ReboundFrame
 rwa [←hh,←hv]

#print axioms baseQueryCells3495
#print axioms initialRebound3495
end ATG.PAResearch.ROOT3495
