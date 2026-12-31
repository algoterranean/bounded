import OrdinalCoverage3578
import PaidTest3578
namespace ATG.PAResearch.L3522
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3410 ATG.PAResearch.L3506
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

-- Literal finite tape trit syntax, for actual cap/roster induction.
def zeroBitsD3586(W pos:PATerm):DFormula:=dand (.neg (bitD W pos)) (.neg (bitD W (.add pos (nTerm3101 1))))
theorem zeroBitsExact3586(ρ:A.Env)(W pos:PATerm):
 feval E ρ (zeroBitsD3586 W pos)↔pairAtI M (teval E ρ W) (teval E ρ pos) (N 0):=by
 unfold zeroBitsD3586
 rw [Arithmetic.dand_eval]
 change ((¬feval E ρ (bitD W pos))∧¬feval E ρ (bitD W (.add pos (nTerm3101 1))))↔_
 rw [bitD_internal E H Q,bitD_internal E H Q]
 simp only [Arithmetic.teval,nTermEval3101 A P]
 have h: A.add (teval E ρ pos) (N 1)=sc M (teval E ρ pos):=by unfold sc;rw [show N 1=(M).one from zero_add A C _];rfl
 change (¬(M).bit (teval E ρ pos) (teval E ρ W)∧¬(M).bit (A.add (teval E ρ pos) (N 1)) (teval E ρ W))↔_
 rw [h]
 exact ((payloadPair3506 A P (teval E ρ W) (teval E ρ pos) false).trans (by simp)).symm

theorem onePairExact3586(ρ:A.Env)(W pos:PATerm):
 feval E ρ (oneBitsD3346 W pos)↔pairAtI M (teval E ρ W) (teval E ρ pos) (N 1):=by
 rw [oneBitsExact3346 A P]
 exact ((payloadPair3506 A P (teval E ρ W) (teval E ρ pos) true).trans (by simp)).symm

theorem twoPairExact3586(ρ:A.Env)(W pos:PATerm):
 feval E ρ (twoBitsD3346 W pos)↔pairAtI M (teval E ρ W) (teval E ρ pos) (N 2):=by
 rw [twoBitsExact3346 A P]
 exact ⟨fun h=>Or.inr (Or.inr ⟨rfl,h.1,h.2⟩),fun h=>pairTwoBits3410 A P _ _ h⟩

-- Free variables [q,b,n,T,row,W,total,remain].
def actualCapD3586:DFormula:=dand
 (twoBitsD3346 (.var 5) (capCellT3522 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.zero)))
 (dand
  (twoBitsD3346 (.var 5) (capCellT3522 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.succ (.var 6))))
  (.all (.imp (dlt (.zero) (.var 0)) (.imp (dle (.var 0) (.var 7))
   (dand
    (.imp (dle (.var 0) (.var 8)) (oneBitsD3346 (.var 6) (capCellT3522 (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 0))))
    (.imp (dlt (.var 8) (.var 0)) (zeroBitsD3586 (.var 6) (capCellT3522 (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 0)))))))))

def actualCapEnv3586(A:Arithmetic.{0})(q b n T row W total remain:A.α):A.Env:=
 fun j=>if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else if j=4 then row else if j=5 then W else if j=6 then total else remain

theorem actualCapExact3586(q b n T row W total remain:A.α):
 feval E (actualCapEnv3586 A q b n T row W total remain) actualCapD3586↔CapTape3522 A P q b n T row W total remain:=by
 unfold actualCapD3586 CapTape3522
 simp only [Arithmetic.dand_eval]
 rw [twoPairExact3586 A P,twoPairExact3586 A P,capCellExact3522 A P,capCellExact3522 A P]
 simp only [Arithmetic.teval,actualCapEnv3586,if_pos,if_neg,scEq3005 A P]
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 change (∀p, feval E (Arithmetic.push p _) (.imp _ (.imp _ _)))↔_
 apply forall_congr';intro p
 change (feval E _ (dlt _ _)→feval E _ (dle _ _)→feval E _ (dand _ _))↔_
 rw [Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,Arithmetic.dand_eval]
 apply imp_congr Iff.rfl
 apply imp_congr Iff.rfl
 apply and_congr
 · change (feval E _ (dle _ _)→feval E _ (oneBitsD3346 _ _))↔_
   rw [Arithmetic.dle_eval E H,onePairExact3586 A P,capCellExact3522 A P];rfl
 · change (feval E _ (dlt _ _)→feval E _ (zeroBitsD3586 _ _))↔_
   rw [Arithmetic.dlt_eval E H,zeroBitsExact3586 A P,capCellExact3522 A P];rfl
#print axioms zeroBitsExact3586
#print axioms onePairExact3586
#print axioms twoPairExact3586
#print axioms actualCapExact3586
end ATG.PAResearch.L3522

namespace ATG.PAResearch.L3522
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3410 ATG.PAResearch.L3506
open ATG.PAResearch.L3434 ATG.PAResearch.L3514 ATG.PAResearch.L3402 ATG.PAResearch.L3386 ATG.PAResearch.L3394
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

-- Free [q,b,n,T,row,W,word,width]; actual literal witness tape.
def actualWitnessD3586:DFormula:=dand
 (twoBitsD3346 (.var 5) (candCellT3402 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.zero)))
 (dand
  (twoBitsD3346 (.var 5) (candCellT3402 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.succ (.var 7))))
  (.all (.imp (dlt (.var 0) (.var 8))
   (dand
    (.imp (bitD (.var 7) (.var 0)) (oneBitsD3346 (.var 6) (candCellT3402 (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.succ (.var 0)))))
    (.imp (.neg (bitD (.var 7) (.var 0))) (zeroBitsD3586 (.var 6) (candCellT3402 (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.succ (.var 0)))))))))

theorem actualWitnessExact3586(q b n T row W w width:A.α):
 feval E (actualCapEnv3586 A q b n T row W w width) actualWitnessD3586↔WitnessTape3434 A P q b n T row W w width:=by
 unfold actualWitnessD3586 WitnessTape3434
 simp only [Arithmetic.dand_eval]
 rw [twoPairExact3586 A P,twoPairExact3586 A P,candCellTExact3402 A P,candCellTExact3402 A P]
 simp only [Arithmetic.teval,actualCapEnv3586,if_pos,if_neg,scEq3005 A P]
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 change (∀p, feval E (Arithmetic.push p _) (.imp _ _))↔_
 apply forall_congr';intro p
 change (feval E _ (dlt _ _)→feval E _ (dand _ _))↔_
 rw [Arithmetic.dlt_eval E H,Arithmetic.dand_eval]
 apply imp_congr Iff.rfl
 apply and_congr
 · change (feval E _ (bitD _ _)→feval E _ (oneBitsD3346 _ _))↔_
   rw [bitD_internal E H Q,onePairExact3586 A P,candCellTExact3402 A P]
   rfl
 · change (¬feval E _ (bitD _ _)→feval E _ (zeroBitsD3586 _ _))↔_
   rw [bitD_internal E H Q,zeroBitsExact3586 A P,candCellTExact3402 A P]
   rfl

-- Same environment, last variable width, word field unused.
def actualBlankD3586:DFormula:=.all (.imp (dlt (.succ (.var 8)) (.var 0))
 (.imp (dle (.var 0) (.var 4)) (zeroBitsD3586 (.var 6)
   (candCellT3402 (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 0)))))
theorem actualBlankExact3586(q b n T row W w width:A.α):
 feval E (actualCapEnv3586 A q b n T row W w width) actualBlankD3586↔BlankTail3514 A P q b n T row W width:=by
 unfold actualBlankD3586 BlankTail3514
 change (∀p, feval E (Arithmetic.push p _) (.imp _ (.imp _ _)))↔_
 apply forall_congr';intro p
 change (feval E _ (dlt _ _)→feval E _ (dle _ _)→feval E _ (zeroBitsD3586 _ _))↔_
 rw [Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,zeroBitsExact3586 A P,candCellTExact3402 A P,scEq3005 A P]
 rfl

-- Same environment, last variable measured input length, word unused.
def actualMeasuredD3586:DFormula:=dand
 (.all (.imp (dlt (.var 0) (.var 8))
   (oneBitsD3346 (.var 6) (cellT3386 (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.succ (.var 0))))))
 (dand (twoBitsD3346 (.var 5) (cellT3386 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.zero)))
 (twoBitsD3346 (.var 5) (cellT3386 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.succ (.var 7)))))
theorem actualMeasuredExact3586(q b n T row W w width:A.α):
 feval E (actualCapEnv3586 A q b n T row W w width) actualMeasuredD3586↔Measured3394 A P q b n T row width W:=by
 unfold actualMeasuredD3586 Measured3394
 simp only [Arithmetic.dand_eval]
 rw [twoBitsExact3346 A P,twoBitsExact3346 A P,cellTExact3386 A P,cellTExact3386 A P]
 apply and_congr ?_ Iff.rfl
 change (∀p, feval E (Arithmetic.push p _) (.imp _ _))↔_
 apply forall_congr';intro p
 change (feval E _ (dlt _ _)→feval E _ (oneBitsD3346 _ _))↔_
 rw [Arithmetic.dlt_eval E H,oneBitsExact3346 A P,cellTExact3386 A P]
 rfl
#print axioms actualWitnessExact3586
#print axioms actualBlankExact3586
#print axioms actualMeasuredExact3586
end ATG.PAResearch.L3522
