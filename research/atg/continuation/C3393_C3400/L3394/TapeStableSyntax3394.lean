import StageUntouched3394
import RestoreSyntax3346
namespace ATG.PAResearch.L3394
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3346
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
local notation "J" => num M 4

def iffD3394(p q:DFormula):DFormula:=dand (.imp p q) (.imp q p)
theorem iffDExact3394(ρ:A.Env)(p q:DFormula):
    feval E ρ (iffD3394 p q)↔(feval E ρ p↔feval E ρ q):=by
  rw [iffD3394,Arithmetic.dand_eval]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

-- free [k,s,q,b,n,T,start,W,h], bound p increases all positions.
def stableCellOldT3394:PATerm:=cellT3346 (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 0)
def stableCellNewT3394:PATerm:=cellT3346 (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 7) (.var 1)) (.var 0)
def stableBothD3394:DFormula:=dand
  (iffD3394 (bitD (.var 8) stableCellOldT3394) (bitD (.var 8) stableCellNewT3394))
  (iffD3394 (bitD (.var 8) (.add stableCellOldT3394 (nTerm3101 1)))
     (bitD (.var 8) (.add stableCellNewT3394 (nTerm3101 1))))
def stableCellsD3394:DFormula:=.all (.imp (dle (.var 0) (.var 6)) stableBothD3394)
def stableCoreD3394:DFormula:=dand
  (bitD (.var 7) (headT3346 (.var 2) (.var 3) (.var 4) (.var 5)
    (.add (.var 6) (.var 0)) (.var 8))) stableCellsD3394
def stableD3394:DFormula:=.imp (dle (.var 0) (.var 1)) stableCoreD3394

def stableEnv3394(A:Arithmetic.{0})(s q b n T start W h:A.α):A.Env:=
  fun i=>if i=0 then s else if i=1 then q else if i=2 then b else if i=3 then n else
    if i=4 then T else if i=5 then start else if i=6 then W else h
def StableTape3394(q b n T start row W h:A.α):Prop:=
  (M).bit (headAtI M q b n T row J h) W∧
  ∀p,leP A p T→
    ((M).bit (cellAtI M q b n T start J p) W↔(M).bit (cellAtI M q b n T row J p) W)∧
    ((M).bit (sc M (cellAtI M q b n T start J p)) W↔(M).bit (sc M (cellAtI M q b n T row J p)) W)

theorem stableExact3394(k s q b n T start W h:A.α):
    feval E (Arithmetic.push k (stableEnv3394 A s q b n T start W h)) stableD3394↔
      (leP A k s→StableTape3394 A P q b n T start (A.add start k) W h):=by
  unfold stableD3394
  change (feval E _ (dle _ _)→feval E _ stableCoreD3394)↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  unfold stableCoreD3394 StableTape3394
  rw [Arithmetic.dand_eval,bitD_internal E H Q,headTExact3346 A P]
  apply and_congr Iff.rfl
  unfold stableCellsD3394
  change (∀p,feval E (Arithmetic.push p (Arithmetic.push k (stableEnv3394 A s q b n T start W h)))
    (dle _ _)→feval E _ stableBothD3394)↔_
  apply forall_congr';intro p
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  unfold stableBothD3394
  rw [Arithmetic.dand_eval,iffDExact3394 A P,iffDExact3394 A P]
  simp only [bitD_internal E H Q,stableCellOldT3394,stableCellNewT3394,
    cellTExact3346 A P,Arithmetic.teval,nTermEval3101 A P,sc]
  rw [show num M 1=(M).one from zero_add A C _]
  rfl
#print axioms iffDExact3394
#print axioms stableExact3394
end ATG.PAResearch.L3394
