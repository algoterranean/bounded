import MeasureSyntax3386
namespace ATG.PAResearch.L3394
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3346 ATG.PAResearch.L3386
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 3
local notation "B" => num M 6

-- After k leftward slot scans, head h satisfies k+h=s. Pure literal
-- arithmetic existential h avoids relying on subtraction as a model term.
-- free [k,s,q,b,n,T,start,W], body bind h: [h,k,s,q,b,n,T,start,W].
def backSlotsD3394:DFormula:=.all (.imp (dlt (.var 0) (.var 3))
  (oneBitsD3346 (.var 9) (cellT3386 (.var 4) (.var 5) (.var 6) (.var 7)
    (.add (.var 8) (.var 2)) (.succ (.var 0)))))
def backBodyD3394:DFormula:=dand (.eq (.add (.var 1) (.var 0)) (.var 2))
  (dand (bitD (.var 8) (stateT3346 (.var 3) (.var 4) (.var 5) (.var 6)
      (.add (.var 7) (.var 1)) (nTerm3101 6)))
  (dand (bitD (.var 8) (inputT3386 (.var 3) (.var 4) (.var 5) (.var 6)
      (.add (.var 7) (.var 1)) (.succ (.var 5))))
  (dand (bitD (.var 8) (headT3386 (.var 3) (.var 4) (.var 5) (.var 6)
      (.add (.var 7) (.var 1)) (.var 0)))
    (dand backSlotsD3394
      (dand (twoBitsD3346 (.var 8) (cellT3386 (.var 3) (.var 4) (.var 5) (.var 6)
          (.add (.var 7) (.var 1)) .zero))
        (twoBitsD3346 (.var 8) (cellT3386 (.var 3) (.var 4) (.var 5) (.var 6)
          (.add (.var 7) (.var 1)) (.succ (.var 2)))))))))
def backD3394:DFormula:=.imp (dle (.var 0) (.var 1)) (.ex backBodyD3394)
def Measured3394(q b n T row s W:A.α):Prop:=
  (∀p,ltP A p s→ oneBits3346 A P W (cellAtI M q b n T row J (A.succ p)))∧
  twoBits3346 A P W (cellAtI M q b n T row J A.zero)∧
  twoBits3346 A P W (cellAtI M q b n T row J (A.succ s))
def BackWidthCore3394(k s q b n T start W:A.α):Prop:=
  ∃h,A.add k h=s∧(M).bit (stateAtI M q b n T (A.add start k) B) W∧
    (M).bit (inputAtI M q b n T (A.add start k) (A.succ n)) W∧
    (M).bit (headAtI M q b n T (A.add start k) J h) W∧
    Measured3394 A P q b n T (A.add start k) s W

theorem backExact3394(k s q b n T start W:A.α):
    feval E (Arithmetic.push k (restoreBaseEnv3346 A s q b n T start W)) backD3394↔
    (leP A k s→BackWidthCore3394 A P k s q b n T start W):=by
  unfold backD3394
  change (feval E _ (dle _ _)→∃h,feval E (Arithmetic.push h (Arithmetic.push k (restoreBaseEnv3346 A s q b n T start W))) backBodyD3394)↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  unfold BackWidthCore3394
  apply exists_congr;intro h
  unfold backBodyD3394 Measured3394
  simp only [Arithmetic.dand_eval]
  rw [bitD_internal E H Q,stateTExact3346 A P,bitD_internal E H Q,inputTExact3386 A P,bitD_internal E H Q,headTExact3386 A P,
    twoBitsExact3346 A P,twoBitsExact3346 A P,cellTExact3386 A P,cellTExact3386 A P,nTermEval3101 A P]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr _ Iff.rfl
  unfold backSlotsD3394
  change (∀p,feval E (Arithmetic.push p (Arithmetic.push h (Arithmetic.push k (restoreBaseEnv3346 A s q b n T start W))))
      (dlt _ _)→feval E _ (oneBitsD3346 _ _))↔_
  apply forall_congr';intro p
  rw [Arithmetic.dlt_eval E H,oneBitsExact3346 A P,cellTExact3386 A P]
  rfl
#print axioms backExact3394
end ATG.PAResearch.L3394
