import ReboundSyntax3475
import PrefixSem3467
import AllPad3347
namespace ATG.PAResearch.ROOT3487
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.Z3339 ATG.PAResearch.Z3347
open ATG.PAResearch.ROOT3455 ATG.PAResearch.Z3467 ATG.PAResearch.Z3475
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
open Arithmetic (feval teval)
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

-- Actual greedy-query invariant expressed in the *same* historical W.
-- No new arbitrary predicate is used as an induction formula.
def RoundState3487(q b n T mx cap F W r row K N U:A.α):Prop:=
  leP A row T∧leP A r T∧K=A.mul (nv M 3) N∧ltP A A.zero N∧
  @RawHead3331 M U N∧GlobalRawGrammar M (GlobalRawCode M U N) N∧
  MaxName3331 (GlobalRawCode M U N) cap∧NumericSat A P U∧
  OutPrefixSem3467 A P q b n T row W r U F∧
  ReboundFrame A P q b n T row (num M 13) (A.succ n) (A.succ mx) mx K U r r W

def RoundExists3487(q b n T mx cap F W r:A.α):Prop:=
  ∃row K N U, RoundState3487 A P q b n T mx cap F W r row K N U

-- Body environment = [U,N,K,row,r,q,b,n,T,mx,cap,F,W].
def roundReboundMap3487:TS:=fun j=>match j with

 |0=>.var 5
 |1=>.var 6
 |2=>.var 7
 |3=>.var 8
 |4=>.var 3

 |5=>coeffT3356 13
 |6=>.succ (.var 7)
 |7=>.succ (.var 9)

 |8=>.var 9
 |9=>.var 2
 |10=>.var 0
 |11=>.var 4

 |12=>.var 4
 |_=>.var 12

def roundStateD3487:DFormula:=
 dand (dle (.var 3) (.var 8)) (dand (dle (.var 4) (.var 8))
 (dand (.eq (.var 2) (.mul (nTerm3101 3) (.var 1))) (dand (dlt .zero (.var 1))
 (dand (headD3339 (.var 0) (.var 1)) (dand (validD3339 (.var 0))
 (dand (maxD3339 (.var 10) (.var 1) (.var 0)) (dand (satD3347 (.var 0))
 (dand (outPrefixSemD3467 (.var 5) (.var 6) (.var 7) (.var 8) (.var 3) (.var 12) (.var 4) (.var 0) (.var 11))
  (substF roundReboundMap3487 reboundD3475)))))))))

include P in
theorem roundStateDExact3487(ρ:A.Env)(hr:leP A (ρ 4) (ρ 9)):
 feval E ρ roundStateD3487↔RoundState3487 A P (ρ 5) (ρ 6) (ρ 7) (ρ 8)
  (ρ 9) (ρ 10) (ρ 11) (ρ 12) (ρ 4) (ρ 3) (ρ 2) (ρ 1) (ρ 0):=by
 unfold roundStateD3487 RoundState3487
 rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H]
 apply and_congr Iff.rfl
 rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H]
 apply and_congr Iff.rfl
 rw [Arithmetic.dand_eval]
 change ((ρ 2=A.mul (teval E ρ (nTerm3101 3)) (ρ 1)) ∧ _)↔_
 rw [nTermEval3101 A P,numNV3085 A P]
 apply and_congr Iff.rfl
 rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H]
 apply and_congr Iff.rfl
 rw [Arithmetic.dand_eval,headD_exact3339 A P]
 change (@RawHead3331 M (ρ 0) (ρ 1) ∧ _)↔_
 apply and_congr_right;intro hh
 rw [Arithmetic.dand_eval,validD_exact3339 A P]
 change (Check A P validRawD3339 (fun _=>ρ 0) ∧ _)↔_
 rw [validRaw_at3339 A P _ _ hh]
 apply and_congr Iff.rfl
 rw [Arithmetic.dand_eval,maxD_exact3339 A P]
 apply and_congr Iff.rfl
 rw [Arithmetic.dand_eval,satD_exact3347 A P]
 apply and_congr Iff.rfl
 rw [Arithmetic.dand_eval,outPrefixSemDExact3467 A P]
 apply and_congr Iff.rfl
 rw [Arithmetic.substF_eval,reboundDExact3475 A P _ (by simpa [roundReboundMap3487,Arithmetic.envT,Arithmetic.teval] using hr)]
 simp only [roundReboundMap3487,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P]
 rfl

-- Free environment = [r,q,b,n,T,mx,cap,F,W].
def roundExistsD3487:DFormula:=
 .imp (dle (.var 0) (.var 5)) (.ex (.ex (.ex (.ex roundStateD3487))))

include P in
theorem roundExistsDExact3487(ρ:A.Env):
 feval E ρ roundExistsD3487↔
 (leP A (ρ 0) (ρ 5) → RoundExists3487 A P (ρ 1) (ρ 2) (ρ 3)
  (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 0)):=by
 unfold roundExistsD3487 RoundExists3487
 change (feval E ρ (dle (.var 0) (.var 5))→∃row K N U,
  feval E (Arithmetic.push U (Arithmetic.push N (Arithmetic.push K (Arithmetic.push row ρ)))) roundStateD3487)↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr_right; intro hr
 apply exists_congr;intro row
 apply exists_congr;intro K
 apply exists_congr;intro N
 apply exists_congr;intro U
 exact roundStateDExact3487 A P _ hr

#print axioms roundStateDExact3487
#print axioms roundExistsDExact3487
end ATG.PAResearch.ROOT3487
