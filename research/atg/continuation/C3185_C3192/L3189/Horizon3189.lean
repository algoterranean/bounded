import TerminalShape3189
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

-- Exact head positions in any old correctly shaped row fit a shorter
-- horizon Z whenever i≤Z. The deleted tail contains no one-hot head.
include P in
theorem headCrop3189(n T Z i W j r:A.α)
    (hshape:shapeI2997 M q b n T i W)(hi:leP A i Z)(hZ:leP A Z T)
    (hj:ltP A j (num M 5))(hr:leP A r T)(hrZ:ltP A Z r):
    ¬(M).bit (headAtI M q b n T i j r) W:=by
  have hh:=hshape.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)
  obtain ⟨p,hpi,hpT,hhot⟩:=hh.1
  intro hb
  have he:r=p:=(hhot r hr).mp hb
  exact lt_not_le A C _ _ hrZ (he.symm ▸ le_trans A C _ _ _ hpi hi)
include P in
theorem headRetain3189(n T Z i W j:A.α)
    (hshape:shapeI2997 M q b n T i W)(hi:leP A i Z)(hZ:leP A Z T)
    (hj:ltP A j (num M 5)):
    ∃p,leP A p i∧leP A p Z∧∀r,leP A r Z→((M).bit (headAtI M q b n T i j r) W↔r=p):=by
  obtain ⟨p,hpi,hpt,hh⟩:=(hshape.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
  exact ⟨p,hpi,le_trans A C _ _ _ hpi hi,fun r hr=>hh r (le_trans A C _ _ _ hr hZ)⟩
#print axioms headCrop3189
#print axioms headRetain3189
end ATG.PAResearch.L2781
