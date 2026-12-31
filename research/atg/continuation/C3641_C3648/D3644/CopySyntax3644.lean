import PrepSkips3644
namespace ATG.PAResearch.D3604
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.D3548 ATG.PAResearch.D3556
open ATG.PAResearch.D3564 ATG.PAResearch.D3572 ATG.PAResearch.D3580 ATG.PAResearch.D3588 ATG.PAResearch.D3596
open ATG.PAResearch.L3386 ATG.PAResearch.L3346 ATG.PAResearch.L3245 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L3338 ATG.PAResearch.L3330
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

-- k,x,q,b,n,T,start,W,S,ip
def copyRowT3644(o:Nat):PATerm:=.add (.var (o+6)) (.var o)
def copyCellT3644(o u:Nat)(p:PATerm):PATerm:=
 anyCellT3540 (.var (o+2)) (.var (o+3)) (.var (o+4)) (.var (o+5)) (copyRowT3644 o) (nTerm3101 u) p
def copyHeadD3644(u:Nat)(p:PATerm):DFormula:=
 bitD (.var 7) (anyHeadT3540 (.var 2) (.var 3) (.var 4) (.var 5) (copyRowT3644 0) (nTerm3101 u) p)
def copyQuietOneD3644(u:Nat):DFormula:=dand (copyHeadD3644 u .zero)
 (.all (.imp (dle (.var 0) (.var 6)) (zeroBitsD3548 (.var 8) (copyCellT3644 1 u (.var 0)))))
def copyQuietD3644:DFormula:=dand (copyQuietOneD3644 1) (dand (copyQuietOneD3644 2) (copyQuietOneD3644 3))
def copyStageHeadD3644:DFormula:=.ex (dand (.eq (.add (.var 0) (.var 1)) (.var 2))
 (bitD (.var 8) (anyHeadT3540 (.var 3) (.var 4) (.var 5) (.var 6) (copyRowT3644 1) (nTerm3101 4) (.var 0))))
def copyCoreD3644:DFormula:=dand
 (bitD (.var 7) (stateT3346 (.var 2) (.var 3) (.var 4) (.var 5) (copyRowT3644 0) (.var 8)))
 (dand (bitD (.var 7) (inputT3386 (.var 2) (.var 3) (.var 4) (.var 5) (copyRowT3644 0) (.var 9)))
 (dand (copyHeadD3644 0 (.succ (.var 0)))
 (dand copyStageHeadD3644
 (dand (echoCellsD3564 4)
 (dand (twoBitsD3346 (.var 7) (copyCellT3644 0 0 .zero))
 (dand (.all (.imp (dlt (.var 0) (.var 1)) (oneBitsD3346 (.var 8) (copyCellT3644 1 0 (.succ (.var 0))))))
 (dand (.all (.imp (dle (.var 0) (.var 6)) (.imp (dlt (.var 1) (.var 0)) (zeroBitsD3548 (.var 8) (copyCellT3644 1 0 (.var 0))))))
 copyQuietD3644)))))))
def copyD3644:DFormula:=.imp (dle (.var 0) (.var 1)) copyCoreD3644
def copyEnv3644(x q b n T start W S ip:A.α):A.Env:=fun i=>match i with
 |0=>x|1=>q|2=>b|3=>n|4=>T|5=>start|6=>W|7=>S|_=>ip
def CopyCore3644(k x q b n T start W S ip:A.α):Prop:=
 let row:=A.add start k
 (M).bit (stateAtI M q b n T row S) W∧
 (M).bit (inputAtI M q b n T row ip) W∧
 (M).bit (headAtI M q b n T row (num M 0) (A.succ k)) W∧
 (∃p,A.add p k=x∧(M).bit (headAtI M q b n T row (num M 4) p) W)∧
 RowCells3572 A P q b n T start row W (num M 4)∧
 twoBits3346 A P W (cellAtI M q b n T row (num M 0) A.zero)∧
 (∀p,ltP A p k→ oneBits3346 A P W (cellAtI M q b n T row (num M 0) (A.succ p)))∧
 (∀p,leP A p T→ltP A k p→zeroBits3548 A P W (cellAtI M q b n T row (num M 0) p))∧
 PrepQuiet3636 A P q b n T row W

include P in
theorem copyQuietOneExact3644(k x q b n T start W S ip:A.α)(u:Nat):
 feval E (Arithmetic.push k (copyEnv3644 A x q b n T start W S ip)) (copyQuietOneD3644 u)↔
 (M).bit (headAtI M q b n T (A.add start k) (num M u) A.zero) W∧
 (∀p,leP A p T→zeroBits3548 A P W (cellAtI M q b n T (A.add start k) (num M u) p)):=by
 unfold copyQuietOneD3644 copyHeadD3644
 rw [Arithmetic.dand_eval,bitD_internal E H Q,anyHeadExact3540 A P,nTermEval3101 A P]
 apply and_congr Iff.rfl
 change (∀p,feval E _ (dle _ _)→feval E _ (zeroBitsD3548 _ _))↔_
 apply forall_congr'
 intro p
 rw [Arithmetic.dle_eval E H,zeroBitsExact3548 A P,copyCellT3644,anyCellExact3540 A P,nTermEval3101 A P]
 rfl
include P in
theorem copyQuietExact3644(k x q b n T start W S ip:A.α):
 feval E (Arithmetic.push k (copyEnv3644 A x q b n T start W S ip)) copyQuietD3644↔
 PrepQuiet3636 A P q b n T (A.add start k) W:=by
 unfold copyQuietD3644
 rw [Arithmetic.dand_eval,Arithmetic.dand_eval,copyQuietOneExact3644 A P,copyQuietOneExact3644 A P,copyQuietOneExact3644 A P]
 constructor
 · rintro ⟨h1,h2,h3⟩ u hu hu4
   interval_cases u <;> assumption
 · intro h
   exact ⟨h 1 (by decide) (by decide),h 2 (by decide) (by decide),h 3 (by decide) (by decide)⟩
include P in
theorem copyExact3644(k x q b n T start W S ip:A.α):
 feval E (Arithmetic.push k (copyEnv3644 A x q b n T start W S ip)) copyD3644↔
 (leP A k x→CopyCore3644 A P k x q b n T start W S ip):=by
 unfold copyD3644
 change (feval E _ (dle _ _)→feval E _ copyCoreD3644)↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 unfold copyCoreD3644 CopyCore3644 copyHeadD3644
 simp only [Arithmetic.dand_eval]
 rw [bitD_internal E H Q,stateTExact3346 A P,bitD_internal E H Q,inputTExact3386 A P,bitD_internal E H Q,anyHeadExact3540 A P,nTermEval3101 A P]
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr
 · unfold copyStageHeadD3644
   change (∃p,feval E _ (dand _ _))↔_
   apply exists_congr
   intro p
   rw [Arithmetic.dand_eval,bitD_internal E H Q,anyHeadExact3540 A P,nTermEval3101 A P]
   rfl
 · apply and_congr
   · unfold echoCellsD3564 RowCells3572
     change (∀p,feval E _ (dle _ _)→feval E _ (dand _ _))↔_
     apply forall_congr'
     intro p
     rw [Arithmetic.dle_eval E H,Arithmetic.dand_eval,bitIffExact3564 A P,bitIffExact3564 A P]
     unfold echoOldCell3564 echoNewCell3564
     rw [echoCellSuccExact3564 A P,echoCellSuccExact3564 A P,anyCellExact3540 A P,anyCellExact3540 A P,nTermEval3101 A P]
     rfl
   · rw [twoBitsExact3346 A P,copyCellT3644,anyCellExact3540 A P,nTermEval3101 A P]
     apply and_congr Iff.rfl
     apply and_congr
     · change (∀p,feval E _ (dlt _ _)→feval E _ (oneBitsD3346 _ _))↔_
       apply forall_congr'
       intro p
       rw [Arithmetic.dlt_eval E H,oneBitsExact3346 A P,copyCellT3644,anyCellExact3540 A P,nTermEval3101 A P]
       rfl
     · apply and_congr
       · change (∀p,feval E _ (dle _ _)→feval E _ (dlt _ _)→feval E _ (zeroBitsD3548 _ _))↔_
         apply forall_congr'
         intro p
         rw [Arithmetic.dle_eval E H,Arithmetic.dlt_eval E H,zeroBitsExact3548 A P,copyCellT3644,anyCellExact3540 A P,nTermEval3101 A P]
         rfl
       · exact copyQuietExact3644 A P k x q b n T start W S ip
#print axioms copyQuietOneExact3644
#print axioms copyQuietExact3644
#print axioms copyExact3644
end ATG.PAResearch.D3604
