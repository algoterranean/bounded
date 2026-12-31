import Put3441
import AppendEnd3447
namespace ATG.PAResearch.A3449
open ATG.PAResearch.A3441
open ATG.PAResearch.A3433
open ATG.PAResearch.A3425
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C











def clausePrefixBit(j:Nat):Nat:=if j=4∨j=5 then 1 else 0
def clausePrefixState(j:Nat):Nat:=if j=6 then 18 else 28+j
theorem prefixPutMap(j:Nat)(hj:j<6):putDest (clausePrefixState j)=clausePrefixState (j+1)∧putBit (clausePrefixState j)=clausePrefixBit j∧28≤clausePrefixState j∧clausePrefixState j≤42:=by
 interval_cases j <;> unfold putDest putBit clausePrefixState clausePrefixBit <;> decide

include P in
theorem firstSixPut(ρ:A.Env)(q b n T start e W F mx B:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)
 (hEnd:leP A (A.add start (num M 6)) T)
 (hBits:∀j:Nat,j<6→(if (M).bit (num M j) B then num M 1 else A.zero)=num M (clausePrefixBit j))
 (hRead:∀j:Nat,j<6→∃v:Nat,v<3∧AppendV A P mx n F (num M 1) (num M 1) (num M j) B A.zero (num M 1) (A.add (appendBase3447 A mx n) (num M j))=num M v)
 (hf:CountFrame A P q b n T start (num M 28) (A.succ n) (num M 2) (appendBase3447 A mx n) mx n F (num M 1) (num M 1) A.zero W):
 ∀j:Nat,j≤6→AppendFrame A P q b n T (A.add start (num M j)) (num M (clausePrefixState j)) (A.succ n) (num M 2) (A.add (appendBase3447 A mx n) (num M j)) mx n F (num M 1) (num M 1) (num M j) B A.zero A.zero W:=by
 intro j
 induction j with
 | zero =>
   intro _
   simp only [show num M 0=A.zero by rfl,(C).add0,clausePrefixState]
   exact countToAppend A P _ _ _ _ _ _ _ _ _ _ _ _ _ B _ hf
 | succ j ih =>
   intro hj
   have hj':j<6:=by omega
   obtain ⟨hd,hbit,hs,hs'⟩:=prefixPutMap j hj'
   have ht:ltP A (A.add start (num M j)) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ _ (numeralLt A P j 6 hj')) hEnd
   obtain ⟨v,hv,hr⟩:=hRead j hj'
   have hw:widthCell A P (num M 1) (num M 2)=num M 0:=by rw [numTwoSucc A P];exact widthCellBlank A P _
   have hh:=putPhysical A P ρ q b n T (A.add start (num M j)) e W F mx n (num M 1) (num M 1) (num M j) B (num M 2) (clausePrefixState j) 0 v ctx ht hs hs' (by decide) hv hw hr
    (by rw [hbit];exact hBits j hj') (ih (by omega))
   rw [hd,shiftedSucc2989 A P,←numSucc2973 A P j] at hh
   exact hh

include P in
theorem actualFirstSixPut(ρ:A.Env)(q b n T start e W F mx B:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hmx:leP A (num M 1) mx)
 (hEnd:leP A (A.add start (num M 6)) T)
 (hBits:∀j:Nat,j<6→(if (M).bit (num M j) B then num M 1 else A.zero)=num M (clausePrefixBit j))
 (hf:CountFrame A P q b n T start (num M 28) (A.succ n) (num M 2) (appendBase3447 A mx n) mx n F (num M 1) (num M 1) A.zero W):
 AppendFrame A P q b n T (A.add start (num M 6)) (num M 18) (A.succ n) (num M 2) (A.add (appendBase3447 A mx n) (num M 6)) mx n F (num M 1) (num M 1) (num M 6) B A.zero A.zero W:=by
 have hr(j:Nat)(hj:j<6):∃v:Nat,v<3∧AppendV A P mx n F (num M 1) (num M 1) (num M j) B A.zero (num M 1) (A.add (appendBase3447 A mx n) (num M j))=num M v:=by
   have hh:=appendEndRead3447 A P mx n F (num M 1) (num M 1) (num M j) B hmx
   by_cases hz:num M j=A.zero
   · exact ⟨2,by decide,by simpa [hz] using hh⟩
   · exact ⟨0,by decide,by simpa [hz] using hh⟩
 have hh:=firstSixPut A P ρ q b n T start e W F mx B ctx hEnd hBits hr hf 6 (by decide)
 exact hh
#print axioms prefixPutMap
#print axioms firstSixPut
#print axioms actualFirstSixPut
end ATG.PAResearch.A3449
