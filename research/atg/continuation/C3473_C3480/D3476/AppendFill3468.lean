import RightMicro3468
namespace ATG.PAResearch.D3468
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.A3369
open ATG.TwoSorted
set_option maxHeartbeats 6000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Actual phase3 zero-fill microstep on already blank scratch cells;
-- old delim wipe and paid tail invariant establish read zero.
include P in
theorem appendData3468(q b E R n T i e W F ip p h k s:A.α)(side:Fin 3)(slot a v:Nat)
    (V:A.α→A.α→A.α)(ctx:CoreCtx3452 A P q b E R n T e W F)(ht:ltP A i T)(hs:ltP A s q)
    (hl:slot<14)(ha:a<4)(hv:v<3)(hg:goodSide side.val v=true)
    (hFrame:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i (coreOrdinal3468 A P q s side.val 3 slot) ip W (cursorHeads3468 A p h) V)
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hW:V (num M 0) p=A.zero)(hV:V (num M 1) h=num M v)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i k) W):
    SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) (coreOrdinal3468 A P q s side.val 3 (slot+1)) ip W
      (cursorHeads3468 A (A.succ p) h) V∧
    (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) k) W∧
    ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i j) W↔
      (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) j) W):=by
  let c:=phaseOut3460 A P q s side.val 3 (slot+1) 0 v 2
  have hc:=appendCore3460 A P (wrapParams A P q b E R) s side slot 0 v hs (by omega) (by decide) hv hg
  simp only [if_pos hl] at hc
  exact rightPreserve3468 A P q b E R n T i e W F ip p h k
    (phaseOrdinal3444 A P q s side.val 3 slot) a 0 v c V ctx ht
    (phaseLive3468 A P q s side 3 slot ⟨by change slot<15;omega,hs⟩)
    (phaseLive3468 A P q s side 3 (slot+1) ⟨by change slot+1<15;omega,hs⟩)
    ha (by decide) hv hc rfl rfl rfl rfl rfl rfl hFrame hIp hInput hW hV hk hOut
#print axioms appendData3468
end ATG.PAResearch.D3468
