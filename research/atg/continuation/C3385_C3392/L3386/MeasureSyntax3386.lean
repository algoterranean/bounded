import MeasureStep3378
import RestoreSyntax3346
namespace ATG.PAResearch.L3386
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3338 ATG.PAResearch.L3378 ATG.PAResearch.L3346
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

def inputT3386(q b n T i p:PATerm):PATerm:=
  .add (baseT3346 q b n T i) (.add (.add q (nTerm3101 2)) p)
def headT3386(q b n T i p:PATerm):PATerm:=
  .add (baseT3346 q b n T i)
    (.add (headerT3346 q n) (.add (.mul (nTerm3101 3) (.add T (nTerm3101 1))) p))
def cellT3386(q b n T i p:PATerm):PATerm:=
  .add (baseT3346 q b n T i)
    (.add (cellsT3346 q n T) (.mul (nTerm3101 2) (.add (.mul (nTerm3101 3) (.add T (nTerm3101 1))) p)))

theorem inputTExact3386(ρ:A.Env)(q b n T i p:PATerm):
    teval E ρ (inputT3386 q b n T i p)=inputAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) (teval E ρ p):=by
  simp only [inputT3386,baseT3346,cellsT3346,headerT3346,Arithmetic.teval,nTermEval3101 A P]
  unfold inputAtI rowBaseI rowSizeI sc
  rw [show num M 1=(M).one from zero_add A C _]
  rfl

theorem headTExact3386(ρ:A.Env)(q b n T i p:PATerm):
    teval E ρ (headT3386 q b n T i p)=headAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) J (teval E ρ p):=by
  simp only [headT3386,baseT3346,cellsT3346,headerT3346,Arithmetic.teval,nTermEval3101 A P]
  unfold headAtI rowBaseI rowSizeI sc
  rw [show num M 1=(M).one from zero_add A C _]
  rfl

theorem cellTExact3386(ρ:A.Env)(q b n T i p:PATerm):
    teval E ρ (cellT3386 q b n T i p)=cellAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) J (teval E ρ p):=by
  simp only [cellT3386,baseT3346,cellsT3346,headerT3346,Arithmetic.teval,nTermEval3101 A P]
  unfold cellAtI rowBaseI rowSizeI sc
  rw [show num M 1=(M).one from zero_add A C _]
  rfl

-- [k,n,q,b,T,start,W] physical state4 and two heads, tape3 marker
-- and all visited unary slots. No external sequence of frames.
def measureVisitedD3386:DFormula:=
  .all (.imp (dlt (.var 0) (.var 1))
    (oneBitsD3346 (.var 7) (cellT3386 (.var 3) (.var 4) (.var 2) (.var 5)
       (.add (.var 6) (.var 1)) (.succ (.var 0)))))
def measureCoreD3386:DFormula:=
  dand (bitD (.var 6) (stateT3346 (.var 2) (.var 3) (.var 1) (.var 4)
      (.add (.var 5) (.var 0)) (nTerm3101 4)))
   (dand (bitD (.var 6) (inputT3386 (.var 2) (.var 3) (.var 1) (.var 4)
      (.add (.var 5) (.var 0)) (.succ (.var 0))))
    (dand (bitD (.var 6) (headT3386 (.var 2) (.var 3) (.var 1) (.var 4)
      (.add (.var 5) (.var 0)) (.succ (.var 0))))
     (dand measureVisitedD3386
        (twoBitsD3346 (.var 6) (cellT3386 (.var 2) (.var 3) (.var 1) (.var 4)
          (.add (.var 5) (.var 0)) .zero)))))
def measureD3386:DFormula:=.imp (dle (.var 0) (.var 1)) measureCoreD3386
def measureEnv3386(A:Arithmetic.{0})(n q b T start W:A.α):A.Env:=
  fun i=>if i=0 then n else if i=1 then q else if i=2 then b else
    if i=3 then T else if i=4 then start else W
def MeasureCore3386(k n q b T start W:A.α):Prop:=
  (M).bit (stateAtI M q b n T (A.add start k) (num M 4)) W∧
  (M).bit (inputAtI M q b n T (A.add start k) (A.succ k)) W∧
  (M).bit (headAtI M q b n T (A.add start k) J (A.succ k)) W∧
  (∀p,ltP A p k→ oneBits3346 A P W (cellAtI M q b n T (A.add start k) J (A.succ p)))∧
  twoBits3346 A P W (cellAtI M q b n T (A.add start k) J A.zero)

theorem measureExact3386(k n q b T start W:A.α):
    feval E (Arithmetic.push k (measureEnv3386 A n q b T start W)) measureD3386↔
      (leP A k n→MeasureCore3386 A P k n q b T start W):=by
  unfold measureD3386
  change (feval E _ (dle _ _)→feval E _ measureCoreD3386)↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  unfold measureCoreD3386 MeasureCore3386
  simp only [Arithmetic.dand_eval]
  rw [bitD_internal E H Q,stateTExact3346 A P,
      bitD_internal E H Q,inputTExact3386 A P,
      bitD_internal E H Q,headTExact3386 A P,
      twoBitsExact3346 A P,cellTExact3386 A P,nTermEval3101 A P]
  apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl
  apply and_congr _ Iff.rfl
  unfold measureVisitedD3386
  change (∀p,feval E (Arithmetic.push p (Arithmetic.push k (measureEnv3386 A n q b T start W)))
      (dlt _ _)→feval E _ (oneBitsD3346 _ _))↔_
  apply forall_congr';intro p
  rw [Arithmetic.dlt_eval E H,oneBitsExact3346 A P,cellTExact3386 A P]
  rfl

#print axioms inputTExact3386
#print axioms headTExact3386
#print axioms cellTExact3386
#print axioms measureExact3386
end ATG.PAResearch.L3386
