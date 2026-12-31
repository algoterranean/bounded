import MacroBudget3508
import MacroInduct3507
import MacroCost3511
namespace ATG.PAResearch.D3516
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3507 ATG.PAResearch.D3508 ATG.PAResearch.ROOT3511
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Exact represented elapsed witness relative to actual call row.
-- No external subtraction and no standard-only time bound.
include P in
theorem elapsedOfRow3516(call row cap:A.α)(hlo:leP A call row)
    (hhi:leP A row (A.add call cap)):
    ∃elapsed,A.add call elapsed=row∧leP A elapsed cap:=by
  obtain ⟨elapsed,he⟩:=hlo
  refine ⟨elapsed,he,?_⟩
  apply add_le_cancel_left A C elapsed cap call
  rwa [he]

include P in
theorem elapsedUnique3516(call row e₁ e₂:A.α)(h₁:A.add call e₁=row)(h₂:A.add call e₂=row):
    e₁=e₂:=by
  exact add_cancel_left A C _ _ _ (h₁.trans h₂.symm)

-- The current literal macro's exact prefix cap and two-row finish
-- reserve fit into one source-step allowance. This is the bound used
-- by the live-route frame and terminal cleanup packet.
include P in
theorem macroStepReserve3516(call row time i T Qw:A.α)
    (hi:ltP A i T)
    (hrow:leP A row (A.add (A.add call (num M 33)) (A.mul (macroCost3511 A P T) i)))
    (hprefix:leP A time (macroWriteCap3508 A P row i))
    (hcap:leP A (A.add (A.add call (num M 33)) (A.mul (macroCost3511 A P T) T)) Qw):
    leP A (A.add time (num M 2)) (A.add (A.add call (num M 33)) (A.mul (macroCost3511 A P T) (A.succ i)))∧
    leP A (A.add time (num M 2)) Qw:=by
  have ht:leP A (A.add time (num M 2)) (A.add row (macroCost3511 A P T)):=by
    apply le_trans A C _ _ _ _ (macroCapBound3508 A P row i T hi)
    rw [add_comm A C time (num M 2),add_comm A C (macroWriteCap3508 A P row i) (num M 2)]
    exact add_mono_left A C _ _ _ hprefix
  have hs:=macroBudgetStep3507 A P call (macroCost3511 A P T) i row _ hrow ht
  exact ⟨hs,le_trans A C _ _ _ hs (le_trans A C _ _ _
    (add_mono_left A C _ _ _ (mul_mono_left A C _ _ _ ((succ_le_lt A C _ _).mpr hi))) hcap)⟩

-- At last live original source step (succ i=T), the physical prefix
-- finish packet has exact elapsed measured from call and bounded by
-- 33 + macroCost*T. Actual phase26 may use at most two dispatch rows.
include P in
theorem lastMacroElapsed3516(call row time i T Tw:A.α)
    (hi:T=A.succ i)
    (hlo:leP A call row)(hstep:leP A row time)
    (hrow:leP A row (A.add (A.add call (num M 33)) (A.mul (macroCost3511 A P T) i)))
    (hprefix:leP A time (macroWriteCap3508 A P row i))
    (hcap:leP A (A.add (A.add call (num M 33)) (A.mul (macroCost3511 A P T) T)) Tw):
    ∃elapsed,A.add call elapsed=time∧
      leP A elapsed (A.add (num M 33) (A.mul (macroCost3511 A P T) T))∧
      leP A (A.add time (num M 2)) Tw:=by
  have hlt:ltP A i T:=hi.symm ▸ lt_self_succ A C i
  obtain ⟨hbound,htw⟩:=macroStepReserve3516 A P call row time i T Tw hlt hrow hprefix hcap
  rw [←hi,add_assoc A C] at hbound
  obtain ⟨elapsed,he,hle⟩:=elapsedOfRow3516 A P call time _ (le_trans A C _ _ _ hlo hstep)
    (le_trans A C _ _ _ (add_ge_left A _ _) hbound)
  exact ⟨elapsed,he,hle,htw⟩

#print axioms elapsedOfRow3516
#print axioms elapsedUnique3516
#print axioms macroStepReserve3516
#print axioms lastMacroElapsed3516
end ATG.PAResearch.D3516
