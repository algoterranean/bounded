import PreparePath3476
namespace ATG.PAResearch.D3484
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.A3369
open ATG.TwoSorted
open Arithmetic (feval)
open scoped Classical
set_option maxHeartbeats 6000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "X" => expanded A C

-- One selected literal source row with an explicit phase destination,
-- preserving the scanned scratch trit and query trit. For read-side
-- control phases only (both old and new params are actual source state).
include P in
theorem phaseCore3484(ρ:A.Env)(s:A.α)(side:Fin 3)(phase next:Fin 27)(slot slot' w v mv:Nat)
    (hs:validShape3380 A P (ρ 2) (.old side phase slot s))(hf:phase.val≠26)(hw:w<3)(hv:v<3)
    (hDispatch:oldDispatch3364 side.val phase.val slot w v=
      outD3364 (st side.val next.val (slotRad3364 next.val) slot') w v mv 1):
    CoreRel A P ρ (phaseOrdinal3444 A P (ρ 2) s side.val phase.val slot) (num M w) (num M v)
      (phaseOut3460 A P (ρ 2) s side.val next.val slot' w v mv):=by
  let x:=phaseOrdinal3444 A P (ρ 2) s side.val phase.val slot
  let c:=phaseOut3460 A P (ρ 2) s side.val next.val slot' w v mv
  apply coreCase3444 A P ρ x w v c (.old side phase slot s) A.zero hw hv
  · exact oldOrdinalExact3444 A P (ρ 2) s side phase slot hs
  · -- read phases cannot request historical source table lookup
    simp [destNeeded3380,needsDest3380,hf]
  · change feval X (openEnv3380 A (coreEnv3444 A P ρ x w v c) s A.zero) (oldDispatch3364 side.val phase.val slot w v)
    rw [hDispatch]
    exact phaseOutExact3460 A P ρ (ρ 2) s x side.val next.val slot' w v w mv rfl

-- Actual read-only silent row. Valid finite phase and slot parameter;
-- all work0/1 cells and old output bits are preserved. Only the scratch
-- head motion and exact selected phase are changed.
include P in
theorem phaseAdvance3484(q b E R n T i e W F ip p p' h k s:A.α)(side:Fin 3)
    (phase next:Fin 27)(slot slot' a w v mv:Nat)
    (V:A.α→A.α→A.α)(ctx:CoreCtx3452 A P q b E R n T e W F)(ht:ltP A i T)
    (hs:validShape3380 A P q (.old side phase slot s))(hs':validShape3380 A P q (.old side next slot' s))
    (ha:a<4)(hw:w<3)(hv:v<3)
    (hc:CoreRel A P (wrapParams A P q b E R) (phaseOrdinal3444 A P q s side.val phase.val slot) (num M w) (num M v)
      (phaseOut3460 A P q s side.val next.val slot' w v mv))
    (hMove:(mv=0∧A.succ p'=p)∨(mv=1∧p'=p)∨(mv=2∧p'=A.succ p))
    (hFrame:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i (coreOrdinal3468 A P q s side.val phase.val slot) ip W (cursorHeads3468 A p h) V)
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hW:V (num M 0) p=num M w)(hV:V (num M 1) h=num M v)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i k) W):
    SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) (coreOrdinal3468 A P q s side.val next.val slot') ip W
      (cursorHeads3468 A p' h) V∧
    (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) k) W∧
    ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i j) W↔
      (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) j) W):=by
  let x:=phaseOrdinal3444 A P q s side.val phase.val slot
  have hx:=phaseLive3468 A P q s side phase slot hs
  have hd:=phaseLive3468 A P q s side next slot' hs'
  rcases hMove with ⟨rfl,hm⟩|⟨rfl,hm⟩|⟨rfl,hm⟩
  · exact leftPreserve3476 A P q b E R n T i e W F ip p p' h k x a w v _ V ctx ht hx hd ha hw hv hc rfl rfl rfl rfl rfl hm rfl hFrame hIp hInput hW hV hk hOut
  · subst p'
    exact stayPreserve3476 A P q b E R n T i e W F ip p h k x a w v _ V ctx ht hx hd ha hw hv hc rfl rfl rfl rfl rfl rfl hFrame hIp hInput hW hV hk hOut
  · subst p'
    exact rightPreserve3468 A P q b E R n T i e W F ip p h k x a w v _ V ctx ht hx hd ha hw hv hc rfl rfl rfl rfl rfl rfl hFrame hIp hInput hW hV hk hOut
#print axioms phaseCore3484
#print axioms phaseAdvance3484
end ATG.PAResearch.D3484
