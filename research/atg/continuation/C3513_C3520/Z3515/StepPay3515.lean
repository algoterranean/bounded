import Repack3515
namespace ATG.PAResearch.Z3515
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395 ATG.PAResearch.A3401 ATG.PAResearch.D3452 ATG.PAResearch.D3468 ATG.PAResearch.D3444 ATG.PAResearch.D3460 ATG.PAResearch.D3484 ATG.PAResearch.D3492 ATG.PAResearch.D3508
open ATG.PAResearch.L2581
open ATG.PAResearch.Z3499 ATG.PAResearch.Z3507 ATG.PAResearch.ROOT3511 ATG.PAResearch.ROOT3455 ATG.PAResearch.Z3443 ATG.PAResearch.A3377 ATG.PAResearch.ROOT3479 ATG.PAResearch.ROOT3463
open ATG.TwoSorted PaperI.NativeFormula PaperI.TerminalFormula
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem nextPhasePay3515(row i T Tw time:A.α)
 (hi:ltP A i T)
 (ht:leP A time (macroWriteCap3508 A P row i))
 (hpaid:leP A (A.add (macroWriteCap3508 A P row i) (num M 2)) Tw):
 ltP A (A.succ time) Tw ∧ leP A (A.succ (A.succ time)) (A.add row (macroCost3511 A P T))∧
 leP A (A.succ (A.succ time)) Tw:=by
 have he:A.succ (A.succ (macroWriteCap3508 A P row i))=A.add (macroWriteCap3508 A P row i) (num M 2):=by
   rw [show num M 2=A.succ (A.succ A.zero) by rw [numSucc2973 A P 1,numSucc2973 A P 0];rfl,(C).addS,(C).addS,(C).add0]
 have h2:=ATG.PAResearch.A3417.succMono A P _ _ (ATG.PAResearch.A3417.succMono A P _ _ ht)
 rw [he] at h2
 have hh:=le_trans A C _ _ _ h2 hpaid
 exact ⟨(succ_le_lt A C _ _).mp hh,le_trans A C _ _ _ h2 (macroCapBound3508 A P row i T hi),hh⟩

#print axioms nextPhasePay3515
end ATG.PAResearch.Z3515
