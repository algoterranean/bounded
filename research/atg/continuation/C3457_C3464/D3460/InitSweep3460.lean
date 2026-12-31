import InitMicro3452
namespace ATG.PAResearch.D3460
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.Z3395 ATG.PAResearch.L3229
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem addTimeSucc3460(t:A.α)(z:Nat):A.add t (num M (z+1))=sc M (A.add t (num M z)):=by
  rw [numSucc2973 A P,scEq3005 A P,(C).addS]
include P in
theorem paidStep3460(t T:A.α)(z cap:Nat)(hz:z<cap)
    (hPaid:leP A (A.add t (num M cap)) T):
    ltP A (A.add t (num M z)) T:=lt_le_trans A C _ _ _
      (add_lt_mono_left A C _ _ _ (numeralLt A P z cap hz)) hPaid

-- The first sixteen literal initializer rows run in the same genuine
-- native search history, not in a separate model. Exact time from
-- arbitrary actual call entry and preservation of every old output bit.
include P in
theorem initSweep3460(q0 b0 E0 R0 n T t e W F ip h k:A.α)(a:Nat)(query:A.α→A.α)
    (ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F)
    (hPaid:leP A (A.add t (num M 16)) T)(ha:a<4)(hQ:query h=num M 2)
    (hFrame:SFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T t (num M 67) ip W (initHead3452 A P h 0) (initTape3452 A P query 0))
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T t k) W):
    ∀slot:Nat,slot≤16→
      SFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (A.add t (num M slot)) (A.add (num M 67) (num M slot)) ip W
        (initHead3452 A P h slot) (initTape3452 A P query slot)∧
      (M).bit (sOutLen M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (A.add t (num M slot)) k) W∧
      ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T t j) W↔
        (M).bit (sOutBit M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (A.add t (num M slot)) j) W):=by
  intro slot
  induction slot with
  | zero=>
    intro _
    change SFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (A.add t A.zero) (A.add (num M 67) A.zero) ip W _ _∧_
    simp only [show num M 0=A.zero by rfl,(C).add0];exact ⟨hFrame,hOut,fun _ _=>trivial⟩
  | succ l ih=>
    intro hl
    obtain ⟨hf,ho,hprev⟩:=ih (by omega)
    have ht:=paidStep3460 A P t T l 16 (by omega) hPaid
    obtain ⟨hn,hnout,hbits⟩:=initMicro3452 A P q0 b0 E0 R0 n T (A.add t (num M l)) e W F ip h k l a query
      ctx ht (by omega) ha hQ hf hIp hInput hk ho
    rw [addTimeSucc3460 A P]
    exact ⟨hn,hnout,fun j hj=>(hprev j hj).trans (hbits j hj)⟩
#print axioms addTimeSucc3460
#print axioms paidStep3460
#print axioms initSweep3460
end ATG.PAResearch.D3460
