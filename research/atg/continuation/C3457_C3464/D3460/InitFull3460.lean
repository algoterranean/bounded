import InitRewind3460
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
local notation "Q" q => wrapQ A P q
-- Explicit functions avoid relying on external arithmetic simplifier.
noncomputable def width3460(q:A.α):A.α:=(M).length (A.succ (wrapQ A P q))

include P in
theorem initRewindSweep3460(q0 b0 E0 R0 n T t e W F ip h k:A.α)(a:Nat)(query:A.α→A.α)
    (ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F)
    (hPaid:leP A (A.add t (num M 15)) T)(ha:a<4)(hQ:query h=num M 2)
    (hFrame:SFrame A P (Q q0) (width3460 A P q0) n T t (A.add (num M 67) (initRewind3460 A P q0)) ip W
      (initHead3452 A P h 15) (initTape3452 A P query 17))
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (Q q0) (width3460 A P q0) n T t k) W):
    ∀slot:Nat,slot≤15→
      SFrame A P (Q q0) (width3460 A P q0) n T (A.add t (num M slot)) (A.add (num M 67) (initRewind3460 A P q0)) ip W
        (initHead3452 A P h (15-slot)) (initTape3452 A P query 17)∧
      (M).bit (sOutLen M (Q q0) (width3460 A P q0) n T (A.add t (num M slot)) k) W∧
      ∀j,ltP A j k→((M).bit (sOutBit M (Q q0) (width3460 A P q0) n T t j) W↔
        (M).bit (sOutBit M (Q q0) (width3460 A P q0) n T (A.add t (num M slot)) j) W):=by
  intro slot
  induction slot with
  | zero=>intro _;change SFrame A P (Q q0) (width3460 A P q0) n T (A.add t A.zero) _ _ _ _ _ ∧_
          simp only [show num M 0=A.zero by rfl,(C).add0];exact ⟨hFrame,hOut,fun _ _=>trivial⟩
  | succ l ih=>
    intro hl
    obtain ⟨hf,ho,hprev⟩:=ih (by omega)
    have ht:=paidStep3460 A P t T l 15 (by omega) hPaid
    obtain ⟨hn,hnout,hbits⟩:=initRewindStep3460 A P q0 b0 E0 R0 n T (A.add t (num M l)) e W F ip h k (15-l) a query
      ctx ht (by omega) ha hQ hf hIp hInput hk ho
    rw [if_neg (by omega : 15-l≠0),show 15-l-1=15-(l+1) by omega] at hn
    rw [addTimeSucc3460 A P]
    exact ⟨hn,hnout,fun j hj=>(hprev j hj).trans (hbits j hj)⟩

-- Exact finite initialization from actual call entry 67 through all
-- genuine 33 physical rows, reaching original state0 at the left
-- delimiter with initialized scratch and query unchanged.
include P in
theorem actualInitGrid3460(q0 b0 E0 R0 n T t e W F ip h k:A.α)(a:Nat)(query:A.α→A.α)
    (ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F)
    (hPaid:leP A (A.add t (num M 33)) T)(ha:a<4)(hQ:query h=num M 2)
    (hFrame:SFrame A P (Q q0) (width3460 A P q0) n T t (num M 67) ip W
      (initHead3452 A P h 0) (initTape3452 A P query 0))
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (Q q0) (width3460 A P q0) n T t k) W):
    SFrame A P (Q q0) (width3460 A P q0) n T (A.add t (num M 33)) (A.add (num M 67) (initBoundary3460 A P q0)) ip W
      (initHead3452 A P h 0) (initTape3452 A P query 17)∧
    (M).bit (sOutLen M (Q q0) (width3460 A P q0) n T (A.add t (num M 33)) k) W∧
    ∀j,ltP A j k→((M).bit (sOutBit M (Q q0) (width3460 A P q0) n T t j) W↔
      (M).bit (sOutBit M (Q q0) (width3460 A P q0) n T (A.add t (num M 33)) j) W):=by
  have h16:leP A (A.add t (num M 16)) T:=lt_le A _ _ (paidStep3460 A P t T 16 33 (by decide) hPaid)
  obtain ⟨h1,o1,p1⟩:=initSweep3460 A P q0 b0 E0 R0 n T t e W F ip h k a query ctx h16 ha hQ hFrame hIp hInput hk hOut 16 (by decide)
  obtain ⟨h2,o2,p2⟩:=initLast3460 A P q0 b0 E0 R0 n T (A.add t (num M 16)) e W F ip h k a query ctx
    (paidStep3460 A P t T 16 33 (by decide) hPaid) ha hQ h1 hIp hInput hk o1
  rw [←addTimeSucc3460 A P t 16] at h2 o2 p2
  have h17:leP A (A.add (A.add t (num M 17)) (num M 15)) T:=by
    rw [add_assoc A C,←numAdd2973 A P]
    exact lt_le A _ _ (paidStep3460 A P t T 32 33 (by decide) hPaid)
  obtain ⟨h3,o3,p3⟩:=initRewindSweep3460 A P q0 b0 E0 R0 n T (A.add t (num M 17)) e W F ip h k a query
    ctx h17 ha hQ h2 hIp hInput hk o2 15 (by decide)
  rw [add_assoc A C,←numAdd2973 A P] at h3 o3 p3
  obtain ⟨h4,o4,p4⟩:=initRewindStep3460 A P q0 b0 E0 R0 n T (A.add t (num M 32)) e W F ip h k 0 a query
    ctx (paidStep3460 A P t T 32 33 (by decide) hPaid) (by decide) ha hQ h3 hIp hInput hk o3
  rw [←addTimeSucc3460 A P t 32] at h4 o4 p4
  exact ⟨h4,o4,fun j hj=>(p1 j hj).trans ((p2 j hj).trans ((p3 j hj).trans (p4 j hj)))⟩
#print axioms initRewindSweep3460
#print axioms actualInitGrid3460
end ATG.PAResearch.D3460
