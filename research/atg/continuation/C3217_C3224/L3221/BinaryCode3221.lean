import TypedQ3213
import GodelConsequences2805
namespace ATG.PAResearch.L3213
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781
open ATG.PAResearch.L3205
open PaperI.NativeSATCode
open Arithmetic (feval)
set_option maxHeartbeats 10000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C

-- Closed binary numeral term, directly evaluating to the actual embedded
-- physical word, with no gigantic unary numeral evaluation.
def embedTerm3213:List Bool→PATerm
  | []=>.zero
  | b::bs=>.add (.mul twoT (embedTerm3213 bs)) (if b then .succ .zero else .zero)
include P in
theorem embedTermExact3213(w:List Bool)(ρ:A.Env):
    Arithmetic.teval E ρ (embedTerm3213 w)=embedWord2973 A w:=by
  induction w with
  | nil=>rfl
  | cons b bs ih=>
    cases b<;>simp only [embedTerm3213,embedWord2973,Arithmetic.teval,ih,prependBit]<;>rfl

theorem embedTermBound3213(d:Nat)(w:List Bool):TBound2805 d (embedTerm3213 w):=by
  induction w with
  | nil=>trivial
  | cons b bs ih=>cases b <;> exact ⟨⟨True.intro,ih⟩,True.intro⟩
#print axioms embedTermExact3213
#print axioms embedTermBound3213
end ATG.PAResearch.L3213
