import MarkerEntry3539
namespace ATG.PAResearch.Z3547
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3402 ATG.PAResearch.Z3539
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open scoped Classical
set_option maxHeartbeats 14000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "push" => Arithmetic.push

-- Real equality of both packed physical trit bits at any two row addresses.
def PairEcho3547(W a b:A.α):Prop:=
 ((M).bit a W↔(M).bit b W)∧((M).bit (sc M a) W↔(M).bit (sc M b) W)
def pairEchoD3547(W a b:PATerm):DFormula:=
 dand (iffD3402 (bitD W a) (bitD W b)) (iffD3402 (bitD W (.succ a)) (bitD W (.succ b)))
include P in
theorem pairEchoExact3547(ρ:A.Env)(W a b:PATerm):
 feval E ρ (pairEchoD3547 W a b)↔PairEcho3547 A P (teval E ρ W) (teval E ρ a) (teval E ρ b):=by
 unfold pairEchoD3547 iffD3402 PairEcho3547
 simp only [Arithmetic.dand_eval]
 change (((feval E _ (bitD _ _)→feval E _ (bitD _ _))∧(feval E _ (bitD _ _)→feval E _ (bitD _ _)))∧
     ((feval E _ (bitD _ _)→feval E _ (bitD _ _))∧(feval E _ (bitD _ _)→feval E _ (bitD _ _))))↔_
 simp only [bitD_internal E H Q,Arithmetic.teval,scEq3005 A P]
 exact and_congr iff_iff_implies_and_implies.symm iff_iff_implies_and_implies.symm

-- Copied destinations are physical positions 1..k on code tape3.
def Copied3547(j p k:A.α):Prop:=j=num M 3∧ltP A A.zero p∧leP A p k
def copiedD3547(j p k:PATerm):DFormula:=
 dand (.eq j (nTerm3101 3)) (dand (dlt .zero p) (dle p k))
include P in
theorem copiedExact3547(ρ:A.Env)(j p k:PATerm):
 feval E ρ (copiedD3547 j p k)↔Copied3547 A P (teval E ρ j) (teval E ρ p) (teval E ρ k):=by
 unfold copiedD3547 Copied3547
 simp only [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H]
 change (teval E ρ j=teval E ρ (nTerm3101 3)∧_)↔_
 rw [nTermEval3101 A P];rfl

def ReverseCell3547(q b n T start W L k j p:A.α):Prop:=
 if Copied3547 A P j p k then
   ∃u,A.add p u=A.succ L∧leP A u T∧
     PairEcho3547 A P W (cellAtI M q b n T start A.zero u) (cellAtI M q b n T (A.add start k) j p)
 else PairEcho3547 A P W (cellAtI M q b n T start j p) (cellAtI M q b n T (A.add start k) j p)

-- Free [p,j,x,k,L,q,b,n,T,start,W]; u witness in the copied case.
def revOldCellT3547:PATerm:=allCellT3539 (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 1) (.var 0)
def revNewCellT3547:PATerm:=allCellT3539 (.var 5) (.var 6) (.var 7) (.var 8) (.add (.var 9) (.var 3)) (.var 1) (.var 0)
def revCopiedSourceT3547:PATerm:=allCellT3539 (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) .zero (.var 0)
def revCopiedDestT3547:PATerm:=allCellT3539 (.var 6) (.var 7) (.var 8) (.var 9) (.add (.var 10) (.var 4)) (.var 2) (.var 1)
def reverseCellD3547:DFormula:=
 dor (dand (copiedD3547 (.var 1) (.var 0) (.var 3)) (.ex
   (dand (.eq (.add (.var 1) (.var 0)) (.succ (.var 5)))
    (dand (dle (.var 0) (.var 9))
      (pairEchoD3547 (.var 11) revCopiedSourceT3547 revCopiedDestT3547)))))
 (dand (.neg (copiedD3547 (.var 1) (.var 0) (.var 3)))
   (pairEchoD3547 (.var 10) revOldCellT3547 revNewCellT3547))

include P in
theorem reverseCellExact3547(ρ:A.Env):
 feval E ρ reverseCellD3547↔ReverseCell3547 A P (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 4) (ρ 3) (ρ 1) (ρ 0):=by
 unfold reverseCellD3547 ReverseCell3547
 simp only [Arithmetic.dor_eval,Arithmetic.dand_eval,copiedExact3547 A P,pairEchoExact3547 A P,Arithmetic.teval]
 change ((Copied3547 A P (ρ 1) (ρ 0) (ρ 3)∧(∃u,feval E (push u ρ) (dand _ _)))∨
   (¬feval E ρ (copiedD3547 _ _ _)∧_))↔_
 rw [copiedExact3547 A P]
 simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E H,pairEchoExact3547 A P,revCopiedSourceT3547,revCopiedDestT3547,
    revOldCellT3547,revNewCellT3547,allCellExact3539 A P,Arithmetic.teval]
 by_cases hc:Copied3547 A P (ρ 1) (ρ 0) (ρ 3)
 · simp only [hc,true_and,not_true_eq_false,false_and,or_false,if_true]
   apply exists_congr;intro u;rfl
 · simp [hc];rfl

-- The literal reverse packet records both heads, every unchanged cell,
-- and exact copied bits from the true origin source lane. No external
-- tape function is quantified in the PA induction formula.
def ReversePacket3547(q b n T start W L k x:A.α):Prop:=
 A.add k x=L∧
 (M).bit (stateAtI M q b n T (A.add start k) (num M ecopy3539)) W∧
 (M).bit (inputAtI M q b n T (A.add start k) A.zero) W∧
 leP A x T∧(M).bit (headAtI M q b n T (A.add start k) A.zero x) W∧
 leP A (A.succ k) T∧(M).bit (headAtI M q b n T (A.add start k) (num M 3) (A.succ k)) W∧
 (∀j,ltP A j (num M 5)→j≠A.zero→j≠num M 3→∃h,leP A h T∧
    (M).bit (headAtI M q b n T start j h) W∧(M).bit (headAtI M q b n T (A.add start k) j h) W)∧
 ∀j p,ltP A j (num M 5)→leP A p T→ReverseCell3547 A P q b n T start W L k j p

-- Free [x,k,L,q,b,n,T,start,W]. Other heads bind j and then h.
def reverseOtherHeadsD3547:DFormula:=.all (.imp (dlt (.var 0) (nTerm3101 5))
 (.imp (.neg (.eq (.var 0) .zero)) (.imp (.neg (.eq (.var 0) (nTerm3101 3))) (.ex
  (dand (dle (.var 0) (.var 8))
   (dand (bitD (.var 10) (allHeadT3539 (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 1) (.var 0)))
    (bitD (.var 10) (allHeadT3539 (.var 5) (.var 6) (.var 7) (.var 8) (.add (.var 9) (.var 3)) (.var 1) (.var 0)))))))))
def reverseAllCellsD3547:DFormula:=.all (.all
 (.imp (dlt (.var 1) (nTerm3101 5)) (.imp (dle (.var 0) (.var 8)) reverseCellD3547)))
def reverseNowT3547:PATerm:=.add (.var 7) (.var 1)
def reversePacketD3547:DFormula:=
 dand (.eq (.add (.var 1) (.var 0)) (.var 2))
 (dand (bitD (.var 8) (stateT3346 (.var 3) (.var 4) (.var 5) (.var 6) reverseNowT3547 (nTerm3101 ecopy3539)))
 (dand (bitD (.var 8) (inputT3386 (.var 3) (.var 4) (.var 5) (.var 6) reverseNowT3547 .zero))
 (dand (dle (.var 0) (.var 6))
 (dand (bitD (.var 8) (allHeadT3539 (.var 3) (.var 4) (.var 5) (.var 6) reverseNowT3547 .zero (.var 0)))
 (dand (dle (.succ (.var 1)) (.var 6))
 (dand (bitD (.var 8) (allHeadT3539 (.var 3) (.var 4) (.var 5) (.var 6) reverseNowT3547 (nTerm3101 3) (.succ (.var 1))))
 (dand reverseOtherHeadsD3547 reverseAllCellsD3547)))))))
def reverseEnv3547(L q b n T start W:A.α):A.Env:=fun j=>match j with |0=>L|1=>q|2=>b|3=>n|4=>T|5=>start|_=>W

include P in
theorem reversePacketExact3547(q b n T start W L k x:A.α):
 feval E (push x (push k (reverseEnv3547 A L q b n T start W))) reversePacketD3547↔
 ReversePacket3547 A P q b n T start W L k x:=by
 unfold reversePacketD3547 ReversePacket3547
 simp only [Arithmetic.dand_eval,bitD_internal E H Q,stateTExact3346 A P,inputTExact3386 A P,
   allHeadExact3539 A P,Arithmetic.dle_eval E H,reverseNowT3547,Arithmetic.teval,nTermEval3101 A P]
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr
 · unfold reverseOtherHeadsD3547
   change (∀j,feval E _ (dlt _ _)→feval E _ (.neg (.eq _ _))→feval E _ (.neg (.eq _ _))→∃h,feval E _ (dand _ _))↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q,allHeadExact3539 A P,Arithmetic.teval,nTermEval3101 A P]
   simp only [Arithmetic.feval,Arithmetic.teval,nTermEval3101 A P]
   rfl
 · unfold reverseAllCellsD3547
   change (∀j p,feval E _ (dlt _ _)→feval E _ (dle _ _)→feval E _ reverseCellD3547)↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,reverseCellExact3547 A P,Arithmetic.teval,nTermEval3101 A P]
   rfl

def reverseGuardD3547:DFormula:=.imp (dle (.var 0) (.var 1)) (.ex reversePacketD3547)
include P in
theorem reverseGuardExact3547(q b n T start W L k:A.α):
 feval E (push k (reverseEnv3547 A L q b n T start W)) reverseGuardD3547↔
 (leP A k L→∃x,ReversePacket3547 A P q b n T start W L k x):=by
 unfold reverseGuardD3547
 change (feval E _ (dle _ _)→∃x,feval E _ reversePacketD3547)↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr_right;intro _
 apply exists_congr;intro x;exact reversePacketExact3547 A P q b n T start W L k x

#print axioms pairEchoExact3547
#print axioms copiedExact3547
#print axioms reverseCellExact3547
#print axioms reversePacketExact3547
#print axioms reverseGuardExact3547
end ATG.PAResearch.Z3547
