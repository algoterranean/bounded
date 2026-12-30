import FrameLive3181
import FirstRecord3173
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
include P in
theorem terminalShape3189(n T x W Z h head cur:A.α)(v:Bool)
    (hh:leP A h (A.succ n))(hn:leP A n T)(hhead:leP A head Z)(ht:leP A Z T)
    (fr:RowFrame3021 A P q b n T x W Z h (if v then q else sc M q) head cur):
    shapeI2997 M q b n T Z W∧(M).bit (stateAtI M q b n T Z (if v then q else sc M q)) W:=by
  have hs:leP A (if v then q else sc M q) (A.succ q):=by
    cases v
    · rw [show sc M q=A.succ q from scEq3005 A P q];exact le_refl A C _
    · exact lt_le A _ _ (lt_self_succ A C _)
  have hpt:=le_trans A C _ _ _ hhead ht
  have hnum(z:A.α):A.add z (num M 2)=A.succ (A.succ z):=by
    rw [show num M 2=A.succ (A.succ A.zero) from numTwo2965 A P,(C).addS,(C).addS,(C).add0]
  have hs':ltP A (if v then q else sc M q) (qSize2973 A P q):=by
    rw [qSize2973,hnum];exact (lt_succ_le A C _ _).mpr hs
  have hh':ltP A h (A.add n (num M 2)):=by rw [hnum];exact (lt_succ_le A C _ _).mpr hh
  exact ⟨frameShape3021 A P q b n T x W h _ Z head cur hs hh hhead hpt hn fr,
    ((frameOneHot3021 A P q b n T x W h _ Z head cur hs' hh' hpt fr).1 _ hs').mpr rfl⟩
#print axioms terminalShape3189
end ATG.PAResearch.L2781
