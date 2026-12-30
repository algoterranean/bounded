import InteriorSplice3149
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

def PrefixSteps3149(n T endp W F:A.α):Prop:=
  ∀i,ltP A i endp→Eval M (stepEnvI M q b n T i A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)

include P in
theorem appendPrefix3149(n T start count W F:A.α)
    (hpre:PrefixSteps3149 A P n T start W F)
    (hsteps:∀k,ltP A k count→Eval M (stepEnvI M q b n T (A.add start k) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)):
    PrefixSteps3149 A P n T (A.add start count) W F:=by
  intro i hi
  by_cases hlt:ltP A i start
  · exact hpre i hlt
  · obtain ⟨k,hk⟩:=not_lt_le A C _ _ hlt
    rw [←hk] at hi ⊢
    exact hsteps k (add_lt_cancel_left A C _ _ start hi)

-- Prefix strictly before a mismatched later splice boundary still
-- transfers every step, including its successor row.
include P in
theorem interiorPrefixTransfer3149(n T start R U V F:A.α)
    (hstart:ltP A start R)(hT:leP A start T)
    (hpre:PrefixSteps3149 A P n T start U F)
    (hdy:∀i,ltP A i T→ltP A (sc M i) R→
      (Eval M (stepEnvI M q b n T i A.zero) (stringsI M codeW U F) (dynStep .decision (free 4) 0)↔
       Eval M (stepEnvI M q b n T i A.zero) (stringsI M codeW V F) (dynStep .decision (free 4) 0))):
    PrefixSteps3149 A P n T start V F:=by
  intro i hi
  have hiT:=lt_le_trans A C _ _ _ hi hT
  have hsR:ltP A (sc M i) R:=by rw [scEq3005 A P];exact le_lt_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hi) hstart
  exact (hdy i hiT hsR).mp (hpre i hi)

-- Matching-boundary splice preserves complete preceding prefix.
include P in
theorem sharedPrefixTransfer3149(n T start U V F:A.α)
    (hT:leP A start T)(hpre:PrefixSteps3149 A P n T start U F)
    (hdy:∀i,ltP A i T→ltP A i start→
      (Eval M (stepEnvI M q b n T i A.zero) (stringsI M codeW U F) (dynStep .decision (free 4) 0)↔
       Eval M (stepEnvI M q b n T i A.zero) (stringsI M codeW V F) (dynStep .decision (free 4) 0))):
    PrefixSteps3149 A P n T start V F:=fun i hi=>(hdy i (lt_le_trans A C _ _ _ hi hT) hi).mp (hpre i hi)

#print axioms appendPrefix3149
#print axioms interiorPrefixTransfer3149
#print axioms sharedPrefixTransfer3149
end ATG.PAResearch.L2781
