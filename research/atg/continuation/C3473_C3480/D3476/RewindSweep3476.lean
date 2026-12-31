import RewindMicro3476
import RightSweep3468
namespace ATG.PAResearch.D3468
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460
open ATG.TwoSorted
open Arithmetic (feval teval)
open scoped Classical
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

-- Variables under all p: p z q b n T old start state ip h1 k W stop
def rewindMap3476:TS:=fun j=>match j with
 | 0=>.var 2 | 1=>.var 3 | 2=>.var 4 | 3=>.var 5 | 4=>.var 6
 | 5=>.add (.var 7) (.var 1) | 6=>.var 8 | 7=>.var 9
 | 8=>.var 0 | 9=>.var 10 | 10=>.var 11 | _=>.var 12
def rewindOut3476:DFormula:=
  .all (.imp (dlt (.var 0) (.var 12))
    (bitEqD3460 (.var 13)
      (outBitT3468 (.var 3) (.var 4) (.var 5) (.var 6) (.var 8) (.var 0))
      (outBitT3468 (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 8) (.var 2)) (.var 0))))
def rewindD3476:DFormula:=
  .all (.imp (.eq (.add (.var 0) (.var 1)) (.var 13)) (dand (substF rewindMap3476 frozenFrameD3460) rewindOut3476))
include P in
theorem rewindExact3476(z q b n T old start s ip h k W stop:A.α):
    feval E (Arithmetic.push z (rightEnv3468 A q b n T old start s ip h k W stop)) rewindD3476↔
      (∀p,A.add p z=stop→FrozenFrame3460 A P q b n T old (A.add start z) s ip p h k W∧
        ∀j,ltP A j k→((M).bit (sOutBit M q b n T start j) W↔(M).bit (sOutBit M q b n T (A.add start z) j) W)):=by
  unfold rewindD3476
  apply forall_congr';intro p
  change (A.add p z=stop→feval E _ (dand _ _))↔_
  rw [Arithmetic.dand_eval,Arithmetic.substF_eval,frozenFrameExact3460 A P]
  apply imp_congr Iff.rfl
  apply and_congr Iff.rfl
  unfold rewindOut3476
  change (∀j,feval E (Arithmetic.push j _) (dlt _ _)→feval E _ (bitEqD3460 _ _ _))↔_
  apply forall_congr';intro j
  rw [Arithmetic.dlt_eval E H,bitEqExact3460 A P,outBitTExact3468 A P,outBitTExact3468 A P]
  rfl

-- Actual arbitrary internal leftward traversal; the decreasing physical
-- head p is represented by p+z=stop. Literal induction on elapsed z,
-- not on an externally finite integer. No source-private tape mutation.
include P in
theorem actualRewindSweep3476(q b E0 R n T start e W F ip h k s stop:A.α)
    (side:Fin 3)(a v:Nat)(V:A.α→A.α→A.α)
    (ctx:CoreCtx3452 A P q b E0 R n T e W F)
    (hs:ltP A s q)(ha:a<4)(hv:v<3)(hg:goodSide side.val v=true)
    (hPaid:leP A (A.add start stop) T)
    (hBase:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T start (coreOrdinal3468 A P q s side.val 7 0) ip W (cursorHeads3468 A stop h) V)
    (hBinary:∀p,ltP A A.zero p→leP A p stop→V (num M 0) p=A.zero∨V (num M 0) p=num M 1)
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hV:V (num M 1) h=num M v)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T start k) W):
    ∀z p,A.add p z=stop→
      SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (A.add start z) (coreOrdinal3468 A P q s side.val 7 0) ip W
      (cursorHeads3468 A p h) V∧
      (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (A.add start z) k) W∧
      ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T start j) W↔
        (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (A.add start z) j) W):=by
  let Q:=wrapQ A P q
  let B:=(M).length (A.succ Q)
  let st:=coreOrdinal3468 A P q s side.val 7 0
  let η:=rightEnv3468 A Q B n T start start st ip h k W stop
  have exactD(z:A.α):feval E (Arithmetic.push z η) rewindD3476↔
      (∀p,A.add p z=stop→FrozenFrame3460 A P Q B n T start (A.add start z) st ip p h k W∧
        ∀j,ltP A j k→((M).bit (sOutBit M Q B n T start j) W↔(M).bit (sOutBit M Q B n T (A.add start z) j) W)):=rewindExact3476 A P z Q B n T start start st ip h k W stop
  have hb:feval E (Arithmetic.push A.zero η) rewindD3476:=by
    apply (exactD _).mpr;intro p hp
    rw [(C).add0] at hp
    subst p
    rw [(C).add0]
    exact ⟨frameToFrozen3468 A P Q B n T start start st ip st ip stop h k W _ V hBase hBase hOut,fun _ _=>Iff.rfl⟩
  have step(z:A.α)(hprev:feval E (Arithmetic.push z η) rewindD3476):feval E (Arithmetic.push (A.succ z) η) rewindD3476:=by
    apply (exactD _).mpr
    intro p hp
    have hsum:A.add (A.succ p) z=stop:=by rw [succ_add A C,←(C).addS];exact hp
    have hLe:leP A (A.succ z) stop:=hp ▸ (by rw [add_comm A C];exact add_ge_left A (A.succ z) p)
    have hz:ltP A z stop:=lt_le_trans A C _ _ _ (lt_self_succ A C z) hLe
    have ht:ltP A (A.add start z) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ _ hz) hPaid
    obtain ⟨hf,ho⟩:=frozenToFrame3468 A P Q B n T start (A.add start z) st ip st ip (A.succ p) h k W _ V hBase (((exactD _).mp hprev _ hsum).1)
    have hpLe:leP A (A.succ p) stop:=hsum ▸ add_ge_left A (A.succ p) z
    have hnext: SFrame A P Q B n T (sc M (A.add start z)) st ip W (cursorHeads3468 A p h) V∧
      (M).bit (sOutLen M Q B n T (sc M (A.add start z)) k) W∧
      ∀j,ltP A j k→((M).bit (sOutBit M Q B n T (A.add start z) j) W↔(M).bit (sOutBit M Q B n T (sc M (A.add start z)) j) W):=by
      rcases hBinary (A.succ p) (succ_pos A C _) hpLe with h0|h1
      · exact rewindData3476 A P q b E0 R n T (A.add start z) e W F ip (A.succ p) p h k s side a 0 v V ctx ht hs ha (by decide) hv hg hf hIp hInput rfl h0 hV hk ho
      · exact rewindData3476 A P q b E0 R n T (A.add start z) e W F ip (A.succ p) p h k s side a 1 v V ctx ht hs ha (by decide) hv hg hf hIp hInput rfl h1 hV hk ho
    rw [scEq3005 A P,←(C).addS] at hnext
    exact ⟨frameToFrozen3468 A P Q B n T start (A.add start (A.succ z)) st ip st ip p h k W _ V hBase hnext.1 hnext.2.1,
      fun j hj=>(((exactD _).mp hprev _ hsum).2 j hj).trans (hnext.2.2 j hj)⟩
  intro z p hp
  obtain ⟨hh,hprev⟩:=((exactD _).mp (expanded_induction A C rewindD3476 η hb step z) p hp)
  obtain ⟨hf,ho⟩:=frozenToFrame3468 A P Q B n T start (A.add start z) st ip st ip p h k W _ V hBase hh
  exact ⟨hf,ho,hprev⟩
#print axioms rewindExact3476
#print axioms actualRewindSweep3476
end ATG.PAResearch.D3468
