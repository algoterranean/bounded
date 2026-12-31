import CropRecord3261
import LeastFlag3261
import VariableBound3253
namespace ATG.PAResearch.L3261
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem initialLive3261(q b n T e U F:A.α)(hGood:PrefixGood3253 A P q b n T T e U F):
    LiveAt3261 A P q b n T U A.zero:=by
  obtain ⟨hq,_⟩:=actual_static_dimensions A P q b e U hGood.static
  have hqpos:ltP A A.zero q:=lt_le_trans A C _ _ _ (succ_pos A C A.zero) hq
  have hs:leP A q (sc M q):=by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)
  obtain ⟨s,hsl,hsb⟩:=(hGood.shape A.zero (zero_le A C _)).1
  have hinit:=(initialExact3029 M q b n T e U F).mp hGood.init
  have hz:s=A.zero:=((hsb A.zero (zero_le A C _)).mp hinit.1).symm
  refine ⟨fun h=>?_,fun h=>?_⟩
  · exact ((strictPA3085 A P _ _).mpr hqpos).2 (((hsb q hs).mp h).trans hz).symm
  · have he:=((hsb (sc M q) (le_refl A C _)).mp h).trans hz
    rw [scEq3005 A P] at he
    exact pos_ne_zero A C _ (succ_pos A C q) he

include P in
theorem terminalChoice3261(q b n T e U F:A.α)(hGood:PrefixGood3253 A P q b n T T e U F):
    (∀i,leP A i T→LiveAt3261 A P q b n T U i)∨
    ∃z v V, leP A z T∧
      Eval M (stepEnvI M q b n z A.zero A.zero) (stringsI M e V F) (firstRecord v)∧
      CropAgreement3261 A P q b n T z U V:=by
  classical
  rcases leastFlag3261 A P q b n T e U F with h|⟨z,hz,hterm,hlive⟩
  · exact Or.inl h
  · apply Or.inr
    have hpos:ltP A A.zero z:=by
      apply (strictPA3085 A P _ _).mp
      exact ⟨zero_le A C _,fun he=>hterm (he ▸ initialLive3261 A P q b n T e U F hGood)⟩
    unfold LiveAt3261 at hterm
    have hcases : (M).bit (stateAtI M q b n T z q) U∨(M).bit (stateAtI M q b n T z (sc M q)) U := by tauto

    rcases hcases with hyes|hno
    · obtain ⟨V,hV,hcrop⟩:=cropRecord3261 A P q b n T z e U F true hz hpos hGood hlive hyes
      exact ⟨z,true,V,hz,hV,hcrop⟩
    · obtain ⟨V,hV,hcrop⟩:=cropRecord3261 A P q b n T z e U F false hz hpos hGood hlive hno
      exact ⟨z,false,V,hz,hV,hcrop⟩
#print axioms initialLive3261
#print axioms terminalChoice3261
end ATG.PAResearch.L3261
