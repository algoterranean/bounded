import QueryReturn3481
import PhysicalConcat3451
import ClearTape3455
namespace ATG.PAResearch.A3481
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.Z3443 ATG.PAResearch.Z3451
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 8000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Read the actual merged child from the same returned zero branch W.
-- No externally supplied later ReboundFrame or concatenation word.
include P in
theorem actualZeroRebound3481(q b n T row mx K U r a B out W:A.α)
 (hr:leP A r mx)(hpay:leP A (A.add (appendBase3447 A mx K) a) T)
 (h:Returned3481 A P q b n T row mx K U r a B out W 0):
 ∃J, QuerySlice3443 A P q b n T row mx (A.add K a) W J∧
  MarkedConcat3443 A P K a U B J∧
  ReboundFrame A P q b n T row (num M 13) (A.succ n) (A.succ mx) mx (A.add K a) J r (A.succ out) W∧
  ¬(M).bit (sOutBit M q b n T row out) W∧
  (∀J',QuerySlice3443 A P q b n T row mx (A.add K a) W J'→J'=J):=by
 have hc:ClearFrame A P q b n T row (num M 13) (A.succ n) (A.succ mx) mx K U r a B (A.succ out) W:=h.1
 obtain ⟨_,hU,hB,_,_,_,_⟩:=clearFullTape3455 A P q b n T row (num M 13) (A.succ n) (A.succ mx) mx K U r a B (A.succ out) W hr hpay hc
 obtain ⟨J,hsl,hcat,huniq⟩:=physicalConcatRead3451 A P q b n T row mx K U a B W hU hB
 obtain ⟨hre,hbit⟩:=returnZeroRebound3481 A P q b n T row mx K U r a B J out W hr hcat.2.2.1 hcat.2.2.2 h
 exact ⟨J,hsl,hcat,hre,hbit,huniq⟩
#print axioms actualZeroRebound3481
end ATG.PAResearch.A3481
