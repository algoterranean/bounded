import CompiledPolynomial3519
import ActualMacro3515
import WholeTerminal3513
namespace ATG.PAResearch.ROOT3519
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.ROOT3511 ATG.PAResearch.ROOT3479 ATG.PAResearch.A3497 ATG.PAResearch.A3513 ATG.PAResearch.Z3515 ATG.PAResearch.Z3459
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Actual full source call, not a source oracle and not a conditional
-- future-frame provider. Literal PA induction supplies every physical
-- macro, genuine last selected phase, terminal movement and cleanup.
include P in
theorem actualProvider3519:WholeProvider3519 A P:=by
 intro q b E0 R0 n T call e W F mx K U r B U0 t Z other ans ctx hrec hcat hr hout hframe hHorizon hBudget
 let raw:=A.add K (unitLength3459 A P r)
 let emax:=A.add (num M 33) (A.mul (macroCost3511 A P t) t)
 have h0:leP A emax (callReserve3511 A P t raw):=by
   unfold emax callReserve3511 endCap3497
   exact le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)
 have hpay:leP A (A.add (A.add call (num M 33)) (A.mul (macroCost3511 A P t) t)) T:=by
   rw [add_assoc A C]
   exact le_trans A C _ _ _ (add_mono_left A C _ _ _ h0) hHorizon
 obtain ⟨i,elapsed,rid,h,side,V,hpred,hElapsed,hPaid,hside,hrid,hn,hin,hgrid,hquery,hf,hhot,hbits⟩:=
   actualLastMacro3515 A P q b E0 R0 n T e W F mx K U (A.succ r) (unitLength3459 A P r) B U0 r call t Z ans
     ctx hrec hcat hpay hr hout hframe
 exact wholeCoreTerminal3513 A P q b E0 R0 n T call (A.add call elapsed) e W F mx K U r B U0 t i Z rid h other
   side ans V ctx hrec hpred hn hin hrid hside hr hcat hquery hgrid hf hout hhot (add_ge_left A _ _)
   (add_mono_left A C _ _ _ hElapsed) hHorizon hBudget

#print axioms actualProvider3519
end ATG.PAResearch.ROOT3519
