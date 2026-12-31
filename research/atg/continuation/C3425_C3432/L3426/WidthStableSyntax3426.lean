import WidthUntouched3426
import RestoreSyntax3346
namespace ATG.PAResearch.L3426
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
local notation "J" => num M 3

def widthHeadT3426(q b n T i p:PATerm):PATerm:=
  .add (baseT3346 q b n T i)
    (.add (headerT3346 q n) (.add (.mul (nTerm3101 3) (.add T (nTerm3101 1))) p))
def widthCellT3426(q b n T i p:PATerm):PATerm:=
  .add (baseT3346 q b n T i)
    (.add (cellsT3346 q n T) (.mul (nTerm3101 2) (.add (.mul (nTerm3101 3) (.add T (nTerm3101 1))) p)))

theorem widthHeadTExact3426(ρ:A.Env)(q b n T i p:PATerm):
    teval E ρ (widthHeadT3426 q b n T i p)=headAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) J (teval E ρ p):=by
  simp only [widthHeadT3426,baseT3346,cellsT3346,headerT3346,Arithmetic.teval,nTermEval3101 A P]
  unfold headAtI rowBaseI rowSizeI sc
  rw [show num M 1=(M).one from zero_add A C _]
  rfl
theorem widthCellTExact3426(ρ:A.Env)(q b n T i p:PATerm):
    teval E ρ (widthCellT3426 q b n T i p)=cellAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) J (teval E ρ p):=by
  simp only [widthCellT3426,baseT3346,cellsT3346,headerT3346,Arithmetic.teval,nTermEval3101 A P]
  unfold cellAtI rowBaseI rowSizeI sc
  rw [show num M 1=(M).one from zero_add A C _]
  rfl

def iffD3426(p q:DFormula):DFormula:=dand (.imp p q) (.imp q p)
theorem iffDExact3426(ρ:A.Env)(p q:DFormula):
    feval E ρ (iffD3426 p q)↔(feval E ρ p↔feval E ρ q):=by
  rw [iffD3426,Arithmetic.dand_eval]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

-- free [k,s,q,b,n,T,start,W,h], bound p increases all positions.
def widthStableCellOldT3426:PATerm:=widthCellT3426 (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 0)
def widthStableCellNewT3426:PATerm:=widthCellT3426 (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 7) (.var 1)) (.var 0)
def widthStableBothD3426:DFormula:=dand
  (iffD3426 (bitD (.var 8) widthStableCellOldT3426) (bitD (.var 8) widthStableCellNewT3426))
  (iffD3426 (bitD (.var 8) (.add widthStableCellOldT3426 (nTerm3101 1)))
     (bitD (.var 8) (.add widthStableCellNewT3426 (nTerm3101 1))))
def widthStableCellsD3426:DFormula:=.all (.imp (dle (.var 0) (.var 6)) widthStableBothD3426)
def widthStableCoreD3426:DFormula:=dand
  (bitD (.var 7) (widthHeadT3426 (.var 2) (.var 3) (.var 4) (.var 5)
    (.add (.var 6) (.var 0)) (.var 8))) widthStableCellsD3426
def widthStableD3426:DFormula:=.imp (dle (.var 0) (.var 1)) widthStableCoreD3426

def widthStableEnv3426(A:Arithmetic.{0})(s q b n T start W h:A.α):A.Env:=
  fun i=>if i=0 then s else if i=1 then q else if i=2 then b else if i=3 then n else
    if i=4 then T else if i=5 then start else if i=6 then W else h
def StableWidth3426(q b n T start row W h:A.α):Prop:=
  (M).bit (headAtI M q b n T row J h) W∧
  ∀p,leP A p T→
    ((M).bit (cellAtI M q b n T start J p) W↔(M).bit (cellAtI M q b n T row J p) W)∧
    ((M).bit (sc M (cellAtI M q b n T start J p)) W↔(M).bit (sc M (cellAtI M q b n T row J p)) W)

theorem widthStableExact3426(k s q b n T start W h:A.α):
    feval E (Arithmetic.push k (widthStableEnv3426 A s q b n T start W h)) widthStableD3426↔
      (leP A k s→StableWidth3426 A P q b n T start (A.add start k) W h):=by
  unfold widthStableD3426
  change (feval E _ (dle _ _)→feval E _ widthStableCoreD3426)↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  unfold widthStableCoreD3426 StableWidth3426
  rw [Arithmetic.dand_eval,bitD_internal E H Q,widthHeadTExact3426 A P]
  apply and_congr Iff.rfl
  unfold widthStableCellsD3426
  change (∀p,feval E (Arithmetic.push p (Arithmetic.push k (widthStableEnv3426 A s q b n T start W h)))
    (dle _ _)→feval E _ widthStableBothD3426)↔_
  apply forall_congr';intro p
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  unfold widthStableBothD3426
  rw [Arithmetic.dand_eval,iffDExact3426 A P,iffDExact3426 A P]
  simp only [bitD_internal E H Q,widthStableCellOldT3426,widthStableCellNewT3426,
    widthCellTExact3426 A P,Arithmetic.teval,nTermEval3101 A P,sc]
  rw [show num M 1=(M).one from zero_add A C _]
  rfl
#print axioms widthHeadTExact3426
#print axioms widthCellTExact3426
#print axioms iffDExact3426
#print axioms widthStableExact3426
end ATG.PAResearch.L3426
