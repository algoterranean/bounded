import CapRow3402
import RestoreSyntax3346
namespace ATG.PAResearch.L3402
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
local notation "J" => num M 2

def candHeadT3402(q b n T i p:PATerm):PATerm:=
  .add (baseT3346 q b n T i)
    (.add (headerT3346 q n) (.add (.mul (nTerm3101 2) (.add T (nTerm3101 1))) p))
def candCellT3402(q b n T i p:PATerm):PATerm:=
  .add (baseT3346 q b n T i)
    (.add (cellsT3346 q n T) (.mul (nTerm3101 2) (.add (.mul (nTerm3101 2) (.add T (nTerm3101 1))) p)))

theorem candHeadTExact3402(ρ:A.Env)(q b n T i p:PATerm):
    teval E ρ (candHeadT3402 q b n T i p)=headAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) J (teval E ρ p):=by
  simp only [candHeadT3402,baseT3346,cellsT3346,headerT3346,Arithmetic.teval,nTermEval3101 A P]
  unfold headAtI rowBaseI rowSizeI sc
  rw [show num M 1=(M).one from zero_add A C _]
  rfl
theorem candCellTExact3402(ρ:A.Env)(q b n T i p:PATerm):
    teval E ρ (candCellT3402 q b n T i p)=cellAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) J (teval E ρ p):=by
  simp only [candCellT3402,baseT3346,cellsT3346,headerT3346,Arithmetic.teval,nTermEval3101 A P]
  unfold cellAtI rowBaseI rowSizeI sc
  rw [show num M 1=(M).one from zero_add A C _]
  rfl

def iffD3402(p q:DFormula):DFormula:=dand (.imp p q) (.imp q p)
theorem iffDExact3402(ρ:A.Env)(p q:DFormula):
    feval E ρ (iffD3402 p q)↔(feval E ρ p↔feval E ρ q):=by
  rw [iffD3402,Arithmetic.dand_eval]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

-- free [k,s,q,b,n,T,start,W,h], bound p increases all positions.
def stableCellOldT3402:PATerm:=candCellT3402 (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 0)
def stableCellNewT3402:PATerm:=candCellT3402 (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 7) (.var 1)) (.var 0)
def stableBothD3402:DFormula:=dand
  (iffD3402 (bitD (.var 8) stableCellOldT3402) (bitD (.var 8) stableCellNewT3402))
  (iffD3402 (bitD (.var 8) (.add stableCellOldT3402 (nTerm3101 1)))
     (bitD (.var 8) (.add stableCellNewT3402 (nTerm3101 1))))
def stableCellsD3402:DFormula:=.all (.imp (dle (.var 0) (.var 6)) stableBothD3402)
def stableCoreD3402:DFormula:=dand
  (bitD (.var 7) (candHeadT3402 (.var 2) (.var 3) (.var 4) (.var 5)
    (.add (.var 6) (.var 0)) (.var 8))) stableCellsD3402
def stableD3402:DFormula:=.imp (dle (.var 0) (.var 1)) stableCoreD3402

def stableEnv3402(A:Arithmetic.{0})(s q b n T start W h:A.α):A.Env:=
  fun i=>if i=0 then s else if i=1 then q else if i=2 then b else if i=3 then n else
    if i=4 then T else if i=5 then start else if i=6 then W else h
def StableCandidate3402(q b n T start row W h:A.α):Prop:=
  (M).bit (headAtI M q b n T row J h) W∧
  ∀p,leP A p T→
    ((M).bit (cellAtI M q b n T start J p) W↔(M).bit (cellAtI M q b n T row J p) W)∧
    ((M).bit (sc M (cellAtI M q b n T start J p)) W↔(M).bit (sc M (cellAtI M q b n T row J p)) W)

theorem stableExact3402(k s q b n T start W h:A.α):
    feval E (Arithmetic.push k (stableEnv3402 A s q b n T start W h)) stableD3402↔
      (leP A k s→StableCandidate3402 A P q b n T start (A.add start k) W h):=by
  unfold stableD3402
  change (feval E _ (dle _ _)→feval E _ stableCoreD3402)↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  unfold stableCoreD3402 StableCandidate3402
  rw [Arithmetic.dand_eval,bitD_internal E H Q,candHeadTExact3402 A P]
  apply and_congr Iff.rfl
  unfold stableCellsD3402
  change (∀p,feval E (Arithmetic.push p (Arithmetic.push k (stableEnv3402 A s q b n T start W h)))
    (dle _ _)→feval E _ stableBothD3402)↔_
  apply forall_congr';intro p
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  unfold stableBothD3402
  rw [Arithmetic.dand_eval,iffDExact3402 A P,iffDExact3402 A P]
  simp only [bitD_internal E H Q,stableCellOldT3402,stableCellNewT3402,
    candCellTExact3402 A P,Arithmetic.teval,nTermEval3101 A P,sc]
  rw [show num M 1=(M).one from zero_add A C _]
  rfl
#print axioms candHeadTExact3402
#print axioms candCellTExact3402
#print axioms iffDExact3402
#print axioms stableExact3402
end ATG.PAResearch.L3402
