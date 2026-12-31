import TokenStep3409
namespace ATG.PAResearch.A3409
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

theorem endEnterTable(v:Nat)(hv:v<3):EchoTable 1 3 0 v 9 1 1:=by
  have ht:=widthTableExact ⟨1,by decide⟩ ⟨3,by decide⟩ ⟨0,by decide⟩ ⟨v,hv⟩ (by decide)
  exact ⟨ht.1,ht.2 0,ht.2 1,ht.2 2,ht.2 3,ht.2 4,ht.2 5⟩

include P in
theorem canonicalEndEnter(ρ:A.Env)(q b n T i e W F h mx:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)
    (hf:WidthFrame A P q b n T i (num M 1) (sc M n) h mx W):
    WidthFrame A P q b n T (sc M i) (num M 9) (sc M n) h mx W:=by
  obtain ⟨v,hv,he⟩:=widthCellNat A P h mx
  apply canonicalEcho A P ρ q b n T i e W F (sc M n) (sc M n) h h mx 1 3 v 9 1 1 ctx ht
    (by decide) (by decide) hv (by decide) (endEnterTable v hv) hf (le_refl A C _) (Or.inr (Or.inl ⟨rfl,rfl⟩)) he
  · exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  · exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)

#print axioms endEnterTable
#print axioms canonicalEndEnter
end ATG.PAResearch.A3409
