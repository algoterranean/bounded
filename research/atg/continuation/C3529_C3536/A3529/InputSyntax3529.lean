import VerifierEntry3410
import CandidateSyntax3402
import MeasureSyntax3386
namespace ATG.PAResearch.A3529
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3402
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
local notation "J" => num M 2

-- free [k,n,q,b,T,start,W,limit]; bind ip, requiring k+ip=limit.
-- Candidate head stays left and actual left sentinel2 remains.
def rewindBodyD3529:DFormula:=dand (.eq (.add (.var 1) (.var 0)) (.var 8))
  (dand (bitD (.var 7) (stateT3346 (.var 3) (.var 4) (.var 2) (.var 5)
    (.add (.var 6) (.var 1)) (nTerm3101 1197)))
   (dand (bitD (.var 7) (inputT3386 (.var 3) (.var 4) (.var 2) (.var 5)
    (.add (.var 6) (.var 1)) (.var 0)))
    (dand (bitD (.var 7) (candHeadT3402 (.var 3) (.var 4) (.var 2) (.var 5)
    (.add (.var 6) (.var 1)) .zero))
     (twoBitsD3346 (.var 7) (candCellT3402 (.var 3) (.var 4) (.var 2) (.var 5)
    (.add (.var 6) (.var 1)) .zero)))))
def rewindD3529:DFormula:=.imp (dle (.var 0) (.var 7)) (.ex rewindBodyD3529)
def rewindEnv3529(A:Arithmetic.{0})(n q b T start W limit:A.α):A.Env:=
  fun i=>if i=0 then n else if i=1 then q else if i=2 then b else if i=3 then T else if i=4 then start else if i=5 then W else limit
def RewindCore3529(k n q b T start W limit:A.α):Prop:=
  ∃ip,A.add k ip=limit∧
    (M).bit (stateAtI M q b n T (A.add start k) (num M 1197)) W∧
    (M).bit (inputAtI M q b n T (A.add start k) ip) W∧
    (M).bit (headAtI M q b n T (A.add start k) J A.zero) W∧
    twoBits3346 A P W (cellAtI M q b n T (A.add start k) J A.zero)

theorem rewindExact3529(k n q b T start W limit:A.α):
    feval E (Arithmetic.push k (rewindEnv3529 A n q b T start W limit)) rewindD3529↔
    (leP A k limit→RewindCore3529 A P k n q b T start W limit):=by
  unfold rewindD3529
  change (feval E _ (dle _ _)→∃ip,feval E (Arithmetic.push ip (Arithmetic.push k (rewindEnv3529 A n q b T start W limit))) rewindBodyD3529)↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  unfold RewindCore3529
  apply exists_congr;intro ip
  unfold rewindBodyD3529
  simp only [Arithmetic.dand_eval]
  rw [bitD_internal E H Q,stateTExact3346 A P,bitD_internal E H Q,inputTExact3386 A P,
      bitD_internal E H Q,candHeadTExact3402 A P,twoBitsExact3346 A P,candCellTExact3402 A P,nTermEval3101 A P]
  rfl
#print axioms rewindExact3529
end ATG.PAResearch.A3529
