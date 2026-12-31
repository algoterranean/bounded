import Compile3393
namespace ATG.PAResearch.A3393
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.RankFormula
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem sourcePositive (q b e r:A.α)
    (hs:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else r) (staticFormula .decision)):
    ltP A A.zero q:=by
  have h:leP A (oneA A) q:=hs.2.1
  exact lt_le_trans A C _ _ _ (lt_self_succ A C A.zero) h

#print axioms sourcePositive
end ATG.PAResearch.A3393
