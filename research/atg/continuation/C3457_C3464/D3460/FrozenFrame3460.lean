import FrameSyntax3409
import CoreSilent3452
namespace ATG.PAResearch.D3460
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387
open ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.L3229 ATG.PAResearch.L3245
open Arithmetic (feval teval)
set_option maxHeartbeats 5000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
-- State/input/head positions vary, all work cells compared directly
-- to the baseline actual row in the same historical W. This literal
-- induction predicate does not quantify arbitrary external functions.
def bitEqD3460(W l r:PATerm):DFormula:=dand (.imp (bitD W l) (bitD W r)) (.imp (bitD W r) (bitD W l))
include P in
theorem bitEqExact3460(ρ:A.Env)(W l r:PATerm):
    feval E ρ (bitEqD3460 W l r)↔((M).bit (teval E ρ l) (teval E ρ W)↔(M).bit (teval E ρ r) (teval E ρ W)):=by
  unfold bitEqD3460
  simp only [Arithmetic.dand_eval,Arithmetic.feval,bitD_internal E H Q]
  exact iff_iff_implies_and_implies.symm

def sameCellD3460(W q b n T old row j p:PATerm):DFormula:=
  let l:=cellT q b n T old j p
  let r:=cellT q b n T row j p
  dand (bitEqD3460 W l r) (bitEqD3460 W (.succ l) (.succ r))

-- [q,b,n,T,old,row,s,ip,head0,head1,k,W]
def frozenFrameD3460:DFormula:=
  dand (dle (.var 8) (.var 3))
  (dand (dle (.var 9) (.var 3))
  (dand (bitD (.var 11) (stateT (.var 0) (.var 1) (.var 2) (.var 3) (.var 5) (.var 6)))
  (dand (bitD (.var 11) (inputT (.var 0) (.var 1) (.var 2) (.var 3) (.var 5) (.var 7)))
  (dand (bitD (.var 11) (headT (.var 0) (.var 1) (.var 2) (.var 3) (.var 5) .zero (.var 8)))
  (dand (bitD (.var 11) (headT (.var 0) (.var 1) (.var 2) (.var 3) (.var 5) (coeffT3356 1) (.var 9)))
  (dand (bitD (.var 11) (outLenT (.var 0) (.var 1) (.var 2) (.var 3) (.var 5) (.var 10)))
    (.all (.imp (dle (.var 0) (.var 4))
      (dand (sameCellD3460 (.var 12) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) .zero (.var 0))
            (sameCellD3460 (.var 12) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (coeffT3356 1) (.var 0)))))))))))

def SameCell3460(q b n T old row j p W:A.α):Prop:=
  ((M).bit (sCellAt M q b n T old j p) W↔(M).bit (sCellAt M q b n T row j p) W)∧
  ((M).bit (sc M (sCellAt M q b n T old j p)) W↔(M).bit (sc M (sCellAt M q b n T row j p)) W)
def FrozenFrame3460(q b n T old row s ip h0 h1 k W:A.α):Prop:=
  leP A h0 T∧leP A h1 T∧
  (M).bit (sStateAt M q b n T row s) W∧(M).bit (sInputAt M q b n T row ip) W∧
  (M).bit (sHeadAt M q b n T row A.zero h0) W∧(M).bit (sHeadAt M q b n T row (num M 1) h1) W∧
  (M).bit (sOutLen M q b n T row k) W∧
  ∀p,leP A p T→SameCell3460 A P q b n T old row A.zero p W∧SameCell3460 A P q b n T old row (num M 1) p W

include P in
theorem sameCellExact3460(ρ:A.Env)(W q b n T old row j p:PATerm):
    feval E ρ (sameCellD3460 W q b n T old row j p)↔
    SameCell3460 A P (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T)
      (teval E ρ old) (teval E ρ row) (teval E ρ j) (teval E ρ p) (teval E ρ W):=by
  unfold sameCellD3460 SameCell3460
  simp only [Arithmetic.dand_eval,bitEqExact3460 A P,Arithmetic.teval,cellTExact A P,scEq3005 A P]
  rfl
include P in
theorem frozenFrameExact3460(ρ:A.Env):
    feval E ρ frozenFrameD3460↔FrozenFrame3460 A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 11):=by
  unfold frozenFrameD3460 FrozenFrame3460
  simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q,stateTExact A P,inputTExact A P,headTExact A P,outLenTExact A P,Arithmetic.teval,coeffTExact3356 A P]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  change (∀p,feval E (Arithmetic.push p ρ) (dle _ _)→feval E _ (dand _ _))↔_
  apply forall_congr';intro p
  rw [Arithmetic.dle_eval E H,Arithmetic.dand_eval,sameCellExact3460 A P,sameCellExact3460 A P]
  simp only [Arithmetic.teval,coeffTExact3356 A P]
  rfl
#print axioms bitEqExact3460
#print axioms sameCellExact3460
#print axioms frozenFrameExact3460
end ATG.PAResearch.D3460
