import RoundStep3596
namespace ATG.PAResearch.D3596
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.D3548 ATG.PAResearch.D3556
open ATG.PAResearch.D3564 ATG.PAResearch.D3572 ATG.PAResearch.D3580 ATG.PAResearch.D3588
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


open Arithmetic (beta)
-- Free environment: elapsed0,x1,j2,h3,a4,b5,c6,d7,q8,b9,n10,T11,original12,W13,ip14,h3=15,h4=16.
def roundRowT3596(o:Nat):PATerm:=.add (.var (o+12)) (.var o)
def roundCellT3596(o u:Nat)(p:PATerm):PATerm:=
 anyCellT3540 (.var (o+8)) (.var (o+9)) (.var (o+10)) (.var (o+11)) (roundRowT3596 o) (nTerm3101 u) p
def roundOldCellT3596(u:Nat):PATerm:=anyCellT3540 (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (nTerm3101 u) (.var 0)
def roundHeadD3596(u:Nat)(p:PATerm):DFormula:=
 bitD (.var 13) (anyHeadT3540 (.var 8) (.var 9) (.var 10) (.var 11) (roundRowT3596 0) (nTerm3101 u) p)
def roundCellsD3596(u:Nat):DFormula:=.all (.imp (dle (.var 0) (.var 12))
 (dand (bitIffD3564 (.var 14) (roundOldCellT3596 u) (roundCellT3596 1 u (.var 0)))
  (bitIffD3564 (.var 14) (.add (roundOldCellT3596 u) (nTerm3101 1)) (.add (roundCellT3596 1 u (.var 0)) (nTerm3101 1)))))
def roundOnesD3596(u:Nat):DFormula:=.all (.imp (dlt (.var 0) (.var 2))
 (oneBitsD3346 (.var 14) (roundCellT3596 1 u (.succ (.var 0)))))
def roundTailD3596(u:Nat):DFormula:=.all (.imp (dlt (.succ (.var 2)) (.var 0))
 (.imp (dle (.var 0) (.var 12)) (zeroBitsD3548 (.var 14) (roundCellT3596 1 u (.var 0)))))
def roundBlankD3596(u:Nat):DFormula:=.all (.imp (dle (.var 0) (.var 12))
 (zeroBitsD3548 (.var 14) (roundCellT3596 1 u (.var 0))))
def roundMarkedD3596(u:Nat):DFormula:=
 dand (roundHeadD3596 u (.succ .zero)) (dand (roundOnesD3596 u)
   (dand (twoBitsD3346 (.var 13) (roundCellT3596 0 u .zero))
         (twoBitsD3346 (.var 13) (roundCellT3596 0 u (.succ (.var 1))))))
def roundStateT3596:PATerm:=
 .add (nTerm3101 2202) (.add (nTerm3101 12) (.add (.mul (nTerm3101 6) (.var 2)) .zero))
def roundFrameD3596(parity:Bool):DFormula:=
 let u:=if parity then 2 else 0
 let v:=if parity then 0 else 2
 dand (bitD (.var 13) (stateT3346 (.var 8) (.var 9) (.var 10) (.var 11) (roundRowT3596 0) roundStateT3596))
 (dand (bitD (.var 13) (inputT3386 (.var 8) (.var 9) (.var 10) (.var 11) (roundRowT3596 0) (.var 14)))
 (dand (roundMarkedD3596 u)
 (dand (roundTailD3596 u)
 (dand (roundHeadD3596 v .zero)
 (dand (roundBlankD3596 v)
 (dand (roundHeadD3596 1 (.succ .zero))
 (dand (roundHeadD3596 3 (.var 15))
 (dand (roundHeadD3596 4 (.var 16))
 (dand (roundCellsD3596 1)
 (dand (roundCellsD3596 3) (roundCellsD3596 4)))))))))))
include P in
theorem roundCellsExact3596(ρ:A.Env)(u:Nat):
 feval E ρ (roundCellsD3596 u)↔
 RowCells3572 A P (ρ 8) (ρ 9) (ρ 10) (ρ 11) (ρ 12) (A.add (ρ 12) (ρ 0)) (ρ 13) (num M u):=by
 unfold roundCellsD3596 RowCells3572
 change (∀p,feval E _ (dle _ _)→feval E _ (dand _ _))↔_
 apply forall_congr'
 intro p
 rw [Arithmetic.dle_eval E H,Arithmetic.dand_eval,bitIffExact3564 A P,bitIffExact3564 A P]
 unfold roundOldCellT3596 roundCellT3596
 rw [echoCellSuccExact3564 A P,echoCellSuccExact3564 A P,anyCellExact3540 A P,anyCellExact3540 A P,nTermEval3101 A P]
 rfl
include P in
theorem roundMarkedExact3596(ρ:A.Env)(u:Nat):
 feval E ρ (roundMarkedD3596 u)↔
 MarkedEchoFrame3564 A P (ρ 8) (ρ 9) (ρ 10) (ρ 11) (A.add (ρ 12) (ρ 0)) (ρ 13) (ρ 1) (sc M A.zero) u:=by
 unfold roundMarkedD3596 MarkedEchoFrame3564 roundHeadD3596
 simp only [Arithmetic.dand_eval,bitD_internal E H Q,anyHeadExact3540 A P,nTermEval3101 A P,twoBitsExact3346 A P,
    roundCellT3596,anyCellExact3540 A P]
 rw [scEq3005 A P A.zero]
 apply and_congr Iff.rfl
 apply and_congr _ Iff.rfl
 unfold roundOnesD3596
 change (∀p,feval E _ (dlt _ _)→feval E _ (oneBitsD3346 _ _))↔_
 apply forall_congr'
 intro p
 rw [Arithmetic.dlt_eval E H,oneBitsExact3346 A P,roundCellT3596,anyCellExact3540 A P,nTermEval3101 A P]
 rfl
include P in
theorem roundTailExact3596(ρ:A.Env)(u:Nat):
 feval E ρ (roundTailD3596 u)↔
 (∀p,ltP A (A.succ (ρ 1)) p→leP A p (ρ 11)→zeroBits3548 A P (ρ 13) (cellAtI M (ρ 8) (ρ 9) (ρ 10) (ρ 11) (A.add (ρ 12) (ρ 0)) (num M u) p)):=by
 unfold roundTailD3596
 change (∀p,feval E _ (dlt _ _)→feval E _ (dle _ _)→feval E _ (zeroBitsD3548 _ _))↔_
 apply forall_congr'
 intro p
 rw [Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,zeroBitsExact3548 A P,roundCellT3596,anyCellExact3540 A P,nTermEval3101 A P]
 rfl
include P in
theorem roundBlankExact3596(ρ:A.Env)(u:Nat):
 feval E ρ (roundBlankD3596 u)↔
 (∀p,leP A p (ρ 11)→zeroBits3548 A P (ρ 13) (cellAtI M (ρ 8) (ρ 9) (ρ 10) (ρ 11) (A.add (ρ 12) (ρ 0)) (num M u) p)):=by
 unfold roundBlankD3596
 change (∀p,feval E _ (dle _ _)→feval E _ (zeroBitsD3548 _ _))↔_
 apply forall_congr'
 intro p
 rw [Arithmetic.dle_eval E H,zeroBitsExact3548 A P,roundCellT3596,anyCellExact3540 A P,nTermEval3101 A P]
 rfl
include P in
theorem roundFrameExact3596(ρ:A.Env)(parity:Bool):
 feval E ρ (roundFrameD3596 parity)↔
 RoundFrame3596 A P (ρ 8) (ρ 9) (ρ 10) (ρ 11) (ρ 12) (A.add (ρ 12) (ρ 0)) (ρ 13)
 (roundState3564 A P (ρ 2) 0) (ρ 1) (ρ 14) (ρ 15) (ρ 16) parity:=by
 unfold roundFrameD3596 RoundFrame3596
 simp only [Arithmetic.dand_eval,roundHeadD3596,bitD_internal E H Q,stateTExact3346 A P,inputTExact3386 A P,
    anyHeadExact3540 A P,nTermEval3101 A P,roundMarkedExact3596 A P,roundTailExact3596 A P,
    roundBlankExact3596 A P,roundCellsExact3596 A P]
 rw [scEq3005 A P]
 unfold roundStateT3596
 simp only [Arithmetic.teval,nTermEval3101 A P]
 cases parity <;> rfl
def roundParityD3596(parity:Bool):DFormula:=
 .ex (.eq (.var 3) (.add (.mul (nTerm3101 2) (.var 0)) (nTerm3101 (if parity then 1 else 0))))
include P in
theorem roundParityExact3596(ρ:A.Env)(parity:Bool):
 feval E ρ (roundParityD3596 parity)↔
 ∃z,ρ 2=A.add (A.mul (num M 2) z) (num M (if parity then 1 else 0)):=by
 unfold roundParityD3596
 change (∃z,ρ 2=A.add (A.mul (teval E (Arithmetic.push z ρ) (nTerm3101 2)) z)
    (teval E (Arithmetic.push z ρ) (nTerm3101 (if parity then 1 else 0))))↔_
 simp only [nTermEval3101 A P]
 rfl
#print axioms roundCellsExact3596
#print axioms roundMarkedExact3596
#print axioms roundTailExact3596
#print axioms roundBlankExact3596
#print axioms roundFrameExact3596
#print axioms roundParityExact3596

def roundStageD3596:DFormula:=.imp (dle (.var 0) (.var 1)) (.ex (.ex
 (dand (dbeta (.var 4) (.var 5) (.var 2) (.var 1))
  (dand (dbeta (.var 6) (.var 7) (.var 2) (.var 0))
   (dor (dand (roundParityD3596 false) (roundFrameD3596 false))
        (dand (roundParityD3596 true) (roundFrameD3596 true)))))))
def roundEnv3596(h a b c d q B n T start W ip h3 h4:A.α):A.Env:=fun i=>
 match i with
 | 0=>h | 1=>a | 2=>b | 3=>c | 4=>d | 5=>q | 6=>B | 7=>n | 8=>T | 9=>start
 | 10=>W | 11=>ip | 12=>h3 | _=>h4
def RoundStage3596(j a b c d q B n T start W ip h3 h4:A.α):Prop:=
 ∃parity:Bool,(∃z,j=A.add (A.mul (num M 2) z) (num M (if parity then 1 else 0)))∧
 RoundFrame3596 A P q B n T start (A.add start (beta E c d j)) W (roundState3564 A P j 0) (beta E a b j) ip h3 h4 parity
include P in
theorem roundStageExact3596(j h a b c d q B n T start W ip h3 h4:A.α):
 feval E (Arithmetic.push j (roundEnv3596 A h a b c d q B n T start W ip h3 h4)) roundStageD3596↔
 (leP A j h→RoundStage3596 A P j a b c d q B n T start W ip h3 h4):=by
 unfold roundStageD3596
 change (feval E _ (dle _ _)→∃x t:A.α,feval E _ (dand _ _))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 constructor
 · rintro ⟨x,t,hh⟩
   rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,
      Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,roundParityExact3596 A P,roundParityExact3596 A P,
      roundFrameExact3596 A P,roundFrameExact3596 A P] at hh
   obtain ⟨hx,ht,hh⟩:=hh
   change x=beta E a b j at hx
   change t=beta E c d j at ht
   subst x;subst t
   rcases hh with h0|h1
   · exact ⟨false,h0⟩
   · exact ⟨true,h1⟩
 · rintro ⟨parity,hp,hFrame⟩
   refine ⟨beta E a b j,beta E c d j,?_⟩
   rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,
      Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,roundParityExact3596 A P,roundParityExact3596 A P,
      roundFrameExact3596 A P,roundFrameExact3596 A P]
   refine ⟨rfl,rfl,?_⟩
   cases parity
   · exact Or.inl ⟨hp,hFrame⟩
   · exact Or.inr ⟨hp,hFrame⟩
include P in
theorem actualRoundStages3596(h a b c d q B n T start e W F m ip h3 h4 x:A.α)
 (hTrace:PrefixGood3253 A P q B n T T e W F)
 (hTables:∀j,ltP A j h→∀parity:Bool,(∃z,j=A.add (A.mul (num M 2) z) (num M (if parity then 1 else 0)))→
   InitTables3596 A P q B e W j parity∧BlockTables3580 A P q B e W j parity∧TailTables3588 A P q B e W j (roundState3564 A P (A.succ j) 0) parity)
 (hLive:∀j,ltP A j h→∀p:Nat,p<6→ltP A (roundState3564 A P j p) q)
 (hHistory:∀j,ltP A j h→∃r,DivRel A (beta E a b j) m (beta E a b (A.succ j)) r∧
   beta E c d (A.succ j)=A.add (beta E c d j) (roundCost3532 A P (beta E a b j) (beta E a b (A.succ j))))
 (hX0:beta E a b A.zero=x)(hTime0:beta E c d A.zero=A.zero)
 (hTimes:∀j,leP A j h→leP A (A.add start (beta E c d j)) T)
 (hXs:∀j,leP A j h→leP A (A.succ (beta E a b j)) T)
 (hM:leP A (A.succ m) T)(hip:leP A ip (sc M n))(hh3:leP A h3 T)(hh4:leP A h4 T)
 (hBase:∀p,ltP A p m→ oneBits3346 A P W (cellAtI M q B n T start (num M 1) (A.succ p)))
 (hLeft:twoBits3346 A P W (cellAtI M q B n T start (num M 1) A.zero))
 (hRight:twoBits3346 A P W (cellAtI M q B n T start (num M 1) (A.succ m)))
 (hInit:RoundFrame3596 A P q B n T start start W (roundState3564 A P A.zero 0) x ip h3 h4 false):
 ∀j,leP A j h→RoundStage3596 A P j a b c d q B n T start W ip h3 h4:=by
 let ρ:=roundEnv3596 A h a b c d q B n T start W ip h3 h4
 have hb:feval E (Arithmetic.push A.zero ρ) roundStageD3596:=by
   apply (roundStageExact3596 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
   intro _
   unfold RoundStage3596
   rw [hX0,hTime0,(C).add0]
   refine ⟨false,⟨A.zero,?_⟩,hInit⟩
   change A.zero=A.add (A.mul (num M 2) A.zero) A.zero
   rw [(C).mul0,(C).add0]
 have hs(j:A.α)(hj:feval E (Arithmetic.push j ρ) roundStageD3596):
    feval E (Arithmetic.push (A.succ j) ρ) roundStageD3596:=by
   apply (roundStageExact3596 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
   intro hle
   have hlt:ltP A j h:=(succ_le_lt A C _ _).mp hle
   have hjle:=lt_le A _ _ hlt
   obtain ⟨parity,hPar,hFrame⟩:=(roundStageExact3596 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hj hjle
   obtain ⟨init,tab,tail⟩:=hTables j hlt parity hPar
   obtain ⟨r,hDiv,hTimeEq⟩:=hHistory j hlt
   have ht:leP A (A.add (A.add start (beta E c d j)) (roundCost3532 A P (beta E a b j) (beta E a b (A.succ j)))) T:=by
     rw [add_assoc A C,←hTimeEq];exact hTimes _ hle
   have hNext:=actualRoundStep3596 A P (beta E a b (A.succ j)) (beta E a b j) r q B n T start (A.add start (beta E c d j)) e W F j m ip h3 h4 parity hTrace init tab tail (hLive j hlt) hDiv ht (hXs j hjle) hM (hXs _ hle) hip hh3 hh4 hBase hLeft hRight hFrame
   rw [add_assoc A C,←hTimeEq] at hNext
   exact ⟨!parity,roundParityFlip3596 A P j parity hPar,hNext⟩
 intro j hj
 exact (roundStageExact3596 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C roundStageD3596 ρ hb hs j) hj
#print axioms roundStageExact3596
#print axioms actualRoundStages3596
end ATG.PAResearch.D3596
