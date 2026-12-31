import RightMicro3468
import GridRead3452
import FrameSyntax3409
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
-- Literal induction variable z counts additional right moves after the
-- baseline first phase2 row. Actual current head is succ z, elapsed
-- start+z, fixed live original state and actual original table code.
-- [z,q,b,n,T,old,start,state,ip,h1,k,W,end]
def rightMap3468:TS:=fun j=>match j with
 | 0=>.var 1 | 1=>.var 2 | 2=>.var 3 | 3=>.var 4 | 4=>.var 5
 | 5=>.add (.var 6) (.var 0) | 6=>.var 7 | 7=>.var 8
 | 8=>.succ (.var 0) | 9=>.var 9 | 10=>.var 10 | _=>.var 11
def outBitT3468(q b n T row j:PATerm):PATerm:=
  .add (rowBaseT q b n T row) (.add (outBaseT q n T) (.add (.succ T) j))
include P in
theorem outBitTExact3468(ρ:A.Env)(q b n T row j:PATerm):
    teval E ρ (outBitT3468 q b n T row j)=sOutBit M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ row) (teval E ρ j):=by
  simp only [outBitT3468,rowBaseT,outBaseT,cellBaseT,headBaseT,Arithmetic.teval,coeffTExact3356 A P,sOutBit,sRowBase,sRowSize,sOutBase,sCellBase,sHeadBase,scEq3005 A P]
  rfl
def rightOutD3468:DFormula:=
  .all (.imp (dlt (.var 0) (.var 11))
    (bitEqD3460 (.var 12)
      (outBitT3468 (.var 2) (.var 3) (.var 4) (.var 5) (.var 7) (.var 0))
      (outBitT3468 (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 7) (.var 1)) (.var 0))))
def rightD3468:DFormula:=.imp (dlt (.var 0) (.var 12)) (dand (substF rightMap3468 frozenFrameD3460) rightOutD3468)
def rightEnv3468(q b n T old start s ip h1 k W stop:A.α):A.Env
 | 0=>q | 1=>b | 2=>n | 3=>T | 4=>old | 5=>start | 6=>s | 7=>ip | 8=>h1 | 9=>k | 10=>W | _=>stop
include P in
theorem rightDExact3468(z q b n T old start s ip h1 k W stop:A.α):
    feval E (Arithmetic.push z (rightEnv3468 A q b n T old start s ip h1 k W stop)) rightD3468↔
    (ltP A z stop→FrozenFrame3460 A P q b n T old (A.add start z) s ip (A.succ z) h1 k W∧
      ∀j,ltP A j k→((M).bit (sOutBit M q b n T start j) W↔(M).bit (sOutBit M q b n T (A.add start z) j) W)):=by
  unfold rightD3468
  change (feval E _ (dlt _ _)→feval E _ (dand _ _))↔_
  rw [Arithmetic.dlt_eval E H,Arithmetic.dand_eval,Arithmetic.substF_eval,frozenFrameExact3460 A P]
  apply imp_congr Iff.rfl
  apply and_congr Iff.rfl
  unfold rightOutD3468
  change (∀j,feval E (Arithmetic.push j _) (dlt _ _)→feval E _ (bitEqD3460 _ _ _))↔_
  apply forall_congr';intro j
  rw [Arithmetic.dlt_eval E H,bitEqExact3460 A P,outBitTExact3468 A P,outBitTExact3468 A P]
  rfl

-- Actual arbitrary internal right sweep in one real W_e history,
-- from physical head1 at first phase2 row to actual final right
-- delimiter. V ties to actual historic source-grid bits via GridMatches;
-- literal PA induction compares physical bit pairs of same history.
include P in
theorem actualRightSweep3468(q b E0 R n T old start e W F ip h k s:A.α)
    (side:Fin 3)(a v:Nat)(HH:A.α→A.α)(V:A.α→A.α→A.α)
    (srcQ srcB srcN srcT srcI SW cols sig i0:A.α)
    (ctx:CoreCtx3452 A P q b E0 R n T e W F)
    (hs:ltP A s q)(ha:a<4)(hv:v<3)(hg:goodSide side.val v=true)
    (hPaid:leP A (A.add start (gridEnd3452 A P cols)) T)
    (base:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T old sig i0 W HH V)
    (hGrid:GridMatches3452 A P srcQ srcB srcN srcT srcI SW cols (V (num M 0)))
    (hBase:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T start (coreOrdinal3468 A P q s side.val 2 0) ip W (cursorHeads3468 A (A.succ A.zero) h) V)
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hV:V (num M 1) h=num M v)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T start k) W):
    ∀z,ltP A z (gridEnd3452 A P cols)→
      SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (A.add start z) (coreOrdinal3468 A P q s side.val 2 0) ip W
      (cursorHeads3468 A (A.succ z) h) V∧
      (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (A.add start z) k) W∧
      ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T start j) W↔
        (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (A.add start z) j) W):=by
  let Q:=wrapQ A P q
  let B:=(M).length (A.succ Q)
  let st:=coreOrdinal3468 A P q s side.val 2 0
  let stop:=gridEnd3452 A P cols
  let η:=rightEnv3468 A Q B n T old start st ip h k W stop
  have exactD(z:A.α):feval E (Arithmetic.push z η) rightD3468↔
      (ltP A z stop→FrozenFrame3460 A P Q B n T old (A.add start z) st ip (A.succ z) h k W∧
        ∀j,ltP A j k→((M).bit (sOutBit M Q B n T start j) W↔(M).bit (sOutBit M Q B n T (A.add start z) j) W)):=
    rightDExact3468 A P z Q B n T old start st ip h k W stop
  have hb:feval E (Arithmetic.push A.zero η) rightD3468:=by
    apply (exactD _).mpr;intro _
    rw [(C).add0]
    exact ⟨frameToFrozen3468 A P Q B n T old start sig i0 st ip (A.succ A.zero) h k W HH V base hBase hOut,fun _ _=>Iff.rfl⟩
  have step(z:A.α)(hprev:feval E (Arithmetic.push z η) rightD3468):feval E (Arithmetic.push (A.succ z) η) rightD3468:=by
    apply (exactD _).mpr
    intro hz
    have hz':ltP A z stop:=lt_trans A C _ _ _ (lt_self_succ A C _) hz
    have ht:ltP A (A.add start z) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ _ hz') hPaid
    obtain ⟨hf,ho⟩:=frozenToFrame3468 A P Q B n T old (A.add start z) sig i0 st ip (A.succ z) h k W HH V base (((exactD _).mp hprev hz').1)
    have hi:=gridInteriorBinary3452 A P srcQ srcB srcN srcT srcI SW cols (A.succ z) (V (num M 0)) hGrid (succ_pos A C _) hz
    have hnext: SFrame A P Q B n T (sc M (A.add start z)) st ip W (cursorHeads3468 A (A.succ (A.succ z)) h) V∧
      (M).bit (sOutLen M Q B n T (sc M (A.add start z)) k) W∧
      ∀j,ltP A j k→((M).bit (sOutBit M Q B n T (A.add start z) j) W↔(M).bit (sOutBit M Q B n T (sc M (A.add start z)) j) W):=by
      rcases hi with h0|h1
      · have hn:=rightDataAdvance3468 A P q b E0 R n T (A.add start z) e W F ip (A.succ z) h k s side a 0 v V ctx ht hs ha (by decide) hv hg hf hIp hInput h0 hV hk ho
        exact hn
      · have hn:=rightDataAdvance3468 A P q b E0 R n T (A.add start z) e W F ip (A.succ z) h k s side a 1 v V ctx ht hs ha (by decide) hv hg hf hIp hInput h1 hV hk ho
        exact hn
    rw [scEq3005 A P,←(C).addS] at hnext
    exact ⟨frameToFrozen3468 A P Q B n T old (A.add start (A.succ z)) sig i0 st ip (A.succ (A.succ z)) h k W HH V base hnext.1 hnext.2.1,
      fun j hj=>(((exactD _).mp hprev hz').2 j hj).trans (hnext.2.2 j hj)⟩
  intro z hz
  obtain ⟨hh,hprev⟩:=((exactD _).mp (expanded_induction A C rightD3468 η hb step z) hz)
  obtain ⟨hf,ho⟩:=frozenToFrame3468 A P Q B n T old (A.add start z) sig i0 st ip (A.succ z) h k W HH V base hh
  exact ⟨hf,ho,hprev⟩
#print axioms outBitTExact3468
#print axioms rightDExact3468
#print axioms actualRightSweep3468
end ATG.PAResearch.D3468
