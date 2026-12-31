import GridSyntax3507
import VirtualPA3444
import OutputPrefixSyntax3463
import RightMicro3468
namespace ATG.PAResearch.Z3507
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3452
open ATG.PAResearch.D3364 ATG.PAResearch.D3444 ATG.PAResearch.D3468 ATG.PAResearch.D3460
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.PAResearch.ROOT3463
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic(feval teval)
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

-- Free [h,s,row,i,q,b,n,T,Z,Qw,Bw,Nw,Tw,W,mx,call,out,cost].
def macroOrdinalT3507(q s:PATerm)(side:Nat):PATerm:=
 .add (coeffT3356 67) (.add (affineT3356 (addAff3356 (339477*side,18*side) (oldOff3364 1)) q) (.add (.mul (coeffT3356 1) s) .zero))
include P in
theorem macroOrdinalExact3507(ρ:A.Env)(q s:PATerm)(side:Nat):
 teval E ρ (macroOrdinalT3507 q s side)=coreOrdinal3468 A P (teval E ρ q) (teval E ρ s) side 1 0:=by
 unfold macroOrdinalT3507 coreOrdinal3468 phaseOrdinal3444
 simp only [Arithmetic.teval,affineTExact3356 A P,coeffTExact3356 A P];rfl

def virtualSideD3507(h n:PATerm)(side:Nat):DFormula:=
 if side=0 then .eq h .zero else if side=1 then dand (dlt .zero h) (dle h n) else .eq h (.succ n)
include P in
theorem virtualSideDExact3507(ρ:A.Env)(h n:PATerm)(side:Nat)(hs:side<3):
 feval E ρ (virtualSideD3507 h n side)↔VirtualSide3444 A (teval E ρ n) (teval E ρ h) side:=by
 interval_cases side
 · simp [virtualSideD3507,VirtualSide3444,Arithmetic.feval,Arithmetic.teval];rfl
 · simp [virtualSideD3507,VirtualSide3444,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,Arithmetic.teval];rfl
 · simp [virtualSideD3507,VirtualSide3444,Arithmetic.feval,Arithmetic.teval];rfl

def physicalHeadT3507:PATerm:=.add (.succ (.var 14)) (.var 0)
def sideD3507(side:Nat):DFormula:=
 dand (virtualSideD3507 (.var 0) (.var 6) side)
 (dand (dle physicalHeadT3507 (.var 12))
 (dand (bitD (.var 13) (stateT (.var 9) (.var 10) (.var 11) (.var 12) (.var 2) (macroOrdinalT3507 (.var 4) (.var 1) side)))
 (dand (bitD (.var 13) (inputT (.var 9) (.var 10) (.var 11) (.var 12) (.var 2) (.succ (.var 11))))
 (dand (bitD (.var 13) (headT (.var 9) (.var 10) (.var 11) (.var 12) (.var 2) .zero .zero))
 (dand (bitD (.var 13) (headT (.var 9) (.var 10) (.var 11) (.var 12) (.var 2) (coeffT3356 1) physicalHeadT3507))
 (bitD (.var 13) (outLenT (.var 9) (.var 10) (.var 11) (.var 12) (.var 2) (.var 16))))))))
def MacroPose3507(q n Qw Bw Nw Tw W mx out row s h:A.α)(side:Nat):Prop:=
 VirtualSide3444 A n h side∧leP A (A.add (A.succ mx) h) Tw∧
 (M).bit (sStateAt M Qw Bw Nw Tw row (coreOrdinal3468 A P q s side 1 0)) W∧
 (M).bit (sInputAt M Qw Bw Nw Tw row (A.succ Nw)) W∧
 (M).bit (sHeadAt M Qw Bw Nw Tw row A.zero A.zero) W∧
 (M).bit (sHeadAt M Qw Bw Nw Tw row (num M 1) (A.add (A.succ mx) h)) W∧
 (M).bit (sOutLen M Qw Bw Nw Tw row out) W

include P in
theorem sideExact3507(ρ:A.Env)(side:Nat)(hs:side<3):
 feval E ρ (sideD3507 side)↔MacroPose3507 A P (ρ 4) (ρ 6) (ρ 9) (ρ 10) (ρ 11) (ρ 12) (ρ 13) (ρ 14) (ρ 16) (ρ 2) (ρ 1) (ρ 0) side:=by
 unfold sideD3507 MacroPose3507
 simp only [Arithmetic.dand_eval,virtualSideDExact3507 A P _ _ _ side hs,Arithmetic.dle_eval E H,
  bitD_internal E H Q,stateTExact A P,inputTExact A P,headTExact A P,outLenTExact A P,macroOrdinalExact3507 A P,
  physicalHeadT3507,Arithmetic.teval,coeffTExact3356 A P]
 rfl
def posesD3507:DFormula:=dor (sideD3507 0) (dor (sideD3507 1) (sideD3507 2))
include P in
theorem posesExact3507(ρ:A.Env):
 feval E ρ posesD3507↔∃side:Fin 3,MacroPose3507 A P (ρ 4) (ρ 6) (ρ 9) (ρ 10) (ρ 11) (ρ 12) (ρ 13) (ρ 14) (ρ 16) (ρ 2) (ρ 1) (ρ 0) side.val:=by
 unfold posesD3507
 rw [Arithmetic.dor_eval,Arithmetic.dor_eval,sideExact3507 A P _ 0 (by decide),sideExact3507 A P _ 1 (by decide),sideExact3507 A P _ 2 (by decide)]
 constructor
 · rintro (h|h|h)
   · exact ⟨0,h⟩
   · exact ⟨1,h⟩
   · exact ⟨2,h⟩
 · rintro ⟨s,h⟩
   have hs:s.val=0∨s.val=1∨s.val=2:=by have hs:=s.isLt;omega
   rcases hs with he|he|he
   · exact Or.inl (he ▸ h)
   · exact Or.inr (Or.inl (he ▸ h))
   · exact Or.inr (Or.inr (he ▸ h))

-- Grid syntax substitution preserves the original source row i and
-- actual wrapper row on the same original W, with cols=succ i.
def macroGridMap3507:TS:=fun j=>match j with
 |0=>.var 4|1=>.var 5|2=>.var 6|3=>.var 7|4=>.var 3|5=>.var 8
 |6=>.var 9|7=>.var 10|8=>.var 11|9=>.var 12|10=>.var 2|11=>.var 13|_=>.succ (.var 3)
def macroQueryD3507:DFormula:=.all (.imp (dle (.var 0) (.var 13))
  (sameCellD3460 (.var 14) (.var 10) (.var 11) (.var 12) (.var 13) (.var 16) (.var 3) (coeffT3356 1) (.var 0)))
def macroOutD3507:DFormula:=.all (.imp (dlt (.var 0) (.var 17))
  (bitEqD3460 (.var 14) (outBitT3463 (.var 10) (.var 11) (.var 12) (.var 13) (.var 16) (.var 0))
    (outBitT3463 (.var 10) (.var 11) (.var 12) (.var 13) (.var 3) (.var 0))))
def macroD3507:DFormula:=
 dand (dle (.var 2) (.var 12))
 (dand (dle (.var 15) (.var 2))
 (dand (dle (.var 2) (.add (.add (.var 15) (coeffT3356 33)) (.mul (.var 17) (.var 3))))
 (dand (dlt (.var 1) (.var 4))
 (dand (dle (.var 0) (.succ (.var 6)))
 (dand (bitD (.var 8) (sourceStateT3507 (.var 4) (.var 5) (.var 6) (.var 7) (.var 3) (.var 1)))
 (dand (bitD (.var 8) (sourceInputT3507 (.var 4) (.var 5) (.var 6) (.var 7) (.var 3) (.var 0)))
 (dand (substF macroGridMap3507 gridD3507)
 (dand macroQueryD3507 (dand macroOutD3507 posesD3507)))))))))

def MacroPacket3507(q b n T Z Qw Bw Nw Tw W mx call out cost i row s h:A.α):Prop:=
 leP A row Tw∧leP A call row∧leP A row (A.add (A.add call (num M 33)) (A.mul cost i))∧
 ltP A s q∧leP A h (A.succ n)∧
 (M).bit (stateAtI M q b n T i s) Z∧(M).bit (inputAtI M q b n T i h) Z∧
 GridPacked3507 A P q b n T i Z Qw Bw Nw Tw row W (A.succ i)∧
 (∀p,leP A p Tw→SameCell3460 A P Qw Bw Nw Tw call row (num M 1) p W)∧
 (∀j,ltP A j out→((M).bit (sOutBit M Qw Bw Nw Tw call j) W↔(M).bit (sOutBit M Qw Bw Nw Tw row j) W))∧
 ∃side:Fin 3,MacroPose3507 A P q n Qw Bw Nw Tw W mx out row s h side.val

include P in
theorem macroExact3507(ρ:A.Env):
 feval E ρ macroD3507↔MacroPacket3507 A P (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 11) (ρ 12) (ρ 13) (ρ 14) (ρ 15) (ρ 16) (ρ 17) (ρ 3) (ρ 2) (ρ 1) (ρ 0):=by
 unfold macroD3507 MacroPacket3507
 simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dlt_eval E H,bitD_internal E H Q,
  sourceStateExact3507 A P,sourceInputExact3507 A P,Arithmetic.substF_eval,gridExact3507 A P,posesExact3507 A P,
  macroGridMap3507,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P]
 apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl
 apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr
 · unfold macroQueryD3507
   change (∀p,feval E (Arithmetic.push p ρ) (dle _ _)→feval E (Arithmetic.push p ρ) (sameCellD3460 _ _ _ _ _ _ _ _ _))↔_
   simp only [Arithmetic.dle_eval E H,sameCellExact3460 A P,Arithmetic.teval,coeffTExact3356 A P];rfl
 · apply and_congr _ Iff.rfl
   unfold macroOutD3507
   change (∀j,feval E (Arithmetic.push j ρ) (dlt _ _)→feval E (Arithmetic.push j ρ) (bitEqD3460 _ _ _))↔_
   simp only [Arithmetic.dlt_eval E H,bitEqExact3460 A P,outBitTExact3463 A P,Arithmetic.teval];rfl

#print axioms macroOrdinalExact3507
#print axioms virtualSideDExact3507
#print axioms sideExact3507
#print axioms posesExact3507
#print axioms macroExact3507
end ATG.PAResearch.Z3507
