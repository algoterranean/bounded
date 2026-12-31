import ElapsedBudget3516
import ActualMacro3515
import WholeTerminal3513
namespace ATG.PAResearch.D3516
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3369
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3468 ATG.PAResearch.D3508
open ATG.PAResearch.A3497 ATG.PAResearch.A3513 ATG.PAResearch.Z3507 ATG.PAResearch.Z3515
open ATG.PAResearch.ROOT3511 ATG.PAResearch.ROOT3479 ATG.PAResearch.ROOT3455 ATG.PAResearch.Z3443 ATG.PAResearch.Z3459
open ATG.TwoSorted PaperI.NativeFormula PaperI.TerminalFormula
open scoped Classical
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- The uniform whole-call reserve includes all original-source macros.
-- Makes no new execution claim, only pays the literal source prefix.
include P in
theorem callReserveMacro3516(call srcT raw Tw:A.α)
 (h:leP A (A.add call (callReserve3511 A P srcT raw)) Tw):
 leP A (A.add (A.add call (num M 33)) (A.mul (macroCost3511 A P srcT) srcT)) Tw:=by
  let e:=A.add (num M 33) (A.mul (macroCost3511 A P srcT) srcT)
  have he:leP A e (callReserve3511 A P srcT raw):=by
    unfold callReserve3511 endCap3497
    exact le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)
  rw [add_assoc A C]
  exact le_trans A C _ _ _ (add_mono_left A C _ _ _ he) h

-- Genuine terminal predecessor macro reaches actual phase26, then
-- actual terminal dispatch/cleanup/return establishes original signed
-- CoreReplyPost. Consumes exactly the last literal MacroPacket, not a
-- hypothesized terminal history or abstract output.
include P in
theorem terminalFromLast3516(q b E R n Tw e W F mx K U r B U0 call srcT Z i row s h other:A.α)(ans:Bool)
 (ctx:CoreCtx3452 A P q b E R n Tw e W F)
 (hrec:Eval M (stepEnvI M q b (A.add K (unitLength3459 A P r)) srcT A.zero A.zero) (stringsI M E Z U0) (firstRecord ans))
 (hcat:MarkedConcat3443 A P K (unitLength3459 A P r) U B U0)
 (hr:leP A (A.succ r) mx)(ho:leP A r Tw)
 (hf:ClearFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n Tw call (num M 67) (A.succ n)
   (A.succ mx) mx K U (A.succ r) (unitLength3459 A P r) B r W)
 (hpred:srcT=A.succ i)
 (hp:MacroPacket3507 A P q b (A.add K (unitLength3459 A P r)) srcT Z (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n Tw W mx call r (macroCost3511 A P srcT) i row s h)
 (hHorizon:leP A (A.add call (callReserve3511 A P srcT (A.add K (unitLength3459 A P r)))) Tw)
 (hBudget:leP A (A.add (callReserve3511 A P srcT (A.add K (unitLength3459 A P r))) (flipElapsed3479 A P K (A.succ r))) other):
 CoreReplyPost3497 A P q n Tw call W F mx K U B U0 r E other:=by
  have hi:ltP A i srcT:=hpred.symm ▸ lt_self_succ A C i
  have hpaid:=callReserveMacro3516 A P call srcT (A.add K (unitLength3459 A P r)) Tw hHorizon
  obtain ⟨side,time,rid,V,hside,hlo,hup,hpay,hrid,hn,hin,hw,hgrid,hquery,hframe,hout,hbits⟩:=
    prefixPacketLower3515 A P q b E R n Tw e W F mx K U (A.succ r) (unitLength3459 A P r) B U0 r call srcT Z i row s h ans
      ctx hrec hcat hpaid hr ho hf hi hp
  have hLower:leP A call time:=le_trans A C _ _ _ hp.2.1 hlo
  have hrow:=hp.2.2.1
  obtain ⟨hupper,_⟩:=macroStepReserve3516 A P call row time i srcT Tw hi hrow hup hpaid
  rw [←hpred,add_assoc A C] at hupper
  have hUpper:leP A time (A.add call (A.add (num M 33) (A.mul (macroCost3511 A P srcT) srcT))):=
    le_trans A C _ _ _ (add_ge_left A _ _) hupper
  rw [←hpred] at hgrid
  exact wholeCoreTerminal3513 A P q b E R n Tw call time e W F mx K U r B U0
    srcT i Z rid h other side ans V ctx hrec hpred hn hin hrid hside hr hcat hquery hgrid hframe ho hout hLower hUpper hHorizon hBudget

#print axioms callReserveMacro3516
#print axioms terminalFromLast3516

include P in
theorem wholeCall3516(q b E R n Tw e W F mx K U r B U0 call srcT Z other:A.α)(ans:Bool)
 (ctx:CoreCtx3452 A P q b E R n Tw e W F)
 (hrec:Eval M (stepEnvI M q b (A.add K (unitLength3459 A P r)) srcT A.zero A.zero) (stringsI M E Z U0) (firstRecord ans))
 (hcat:MarkedConcat3443 A P K (unitLength3459 A P r) U B U0)
 (hr:leP A (A.succ r) mx)(ho:leP A r Tw)
 (hf:ClearFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n Tw call (num M 67) (A.succ n)
   (A.succ mx) mx K U (A.succ r) (unitLength3459 A P r) B r W)
 (hHorizon:leP A (A.add call (callReserve3511 A P srcT (A.add K (unitLength3459 A P r)))) Tw)
 (hBudget:leP A (A.add (callReserve3511 A P srcT (A.add K (unitLength3459 A P r))) (flipElapsed3479 A P K (A.succ r))) other):
 CoreReplyPost3497 A P q n Tw call W F mx K U B U0 r E other:=by
  let a:=unitLength3459 A P r
  have hPaid:=callReserveMacro3516 A P call srcT (A.add K a) Tw hHorizon
  obtain ⟨i,elapsed,rid,h,side,V,hpred,hElapsed,hpay,hside,hrid,hn,hin,hgrid,hquery,hframe,hout,hbits⟩:=
    actualLastMacro3515 A P q b E R n Tw e W F mx K U (A.succ r) a B U0 r call srcT Z ans
      ctx hrec hcat hPaid hr ho hf
  exact wholeCoreTerminal3513 A P q b E R n Tw call (A.add call elapsed) e W F mx K U r B U0
    srcT i Z rid h other side ans V ctx hrec hpred hn hin hrid hside hr hcat hquery hgrid hframe ho hout
    (add_ge_left A _ _) (add_mono_left A C _ _ _ hElapsed) hHorizon hBudget
#print axioms wholeCall3516
end ATG.PAResearch.D3516
