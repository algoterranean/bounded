import PutPrefix3449
import PutRun3449
import Scratch3441
import ClauseWord3447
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












def FirstBits(A:Arithmetic.{0})(P:ModelsPA A)(B:A.α):Prop:=
 ∀i:Nat,i<15→((actual_PA_words A P).bit (num (actual_PA_words A P) i) B↔i=4∨i=5∨i=6∨i=9∨i=11∨i=14)

include P in
theorem openingBits(B:A.α)(h:FirstBits A P B)(j:Nat)(hj:j<6):
 (if (M).bit (num M j) B then num M 1 else A.zero)=num M (clausePrefixBit j):=by
 rw [h j (by omega)]
 interval_cases j <;> simp [clausePrefixBit,show num M 0=A.zero by rfl]
include P in
theorem middleBits(B:A.α)(h:FirstBits A P B)(j:Nat)(hj:j<3):
 (if (M).bit (num M (6+j)) B then num M 1 else A.zero)=num M (putBit (strokeRunState j)):=by
 rw [h (6+j) (by omega)]
 interval_cases j <;> simp [putBit,strokeRunState,show num M 0=A.zero by rfl]
include P in
theorem closeBits(B:A.α)(h:FirstBits A P B)(j:Nat)(hj:j<6):
 (if (M).bit (num M (9+j)) B then num M 1 else A.zero)=num M (putBit (suffixRunState j)):=by
 rw [h (9+j) (by omega)]
 interval_cases j <;> simp [putBit,suffixRunState,show num M 0=A.zero by rfl]

noncomputable def rowPlus(start:A.α)(j:Nat):A.α:=A.add start (num M j)
include P in
theorem rowPlusSucc(start:A.α)(j:Nat):sc M (rowPlus A P start j)=rowPlus A P start (j+1):=by
 unfold rowPlus;rw [shiftedSucc2989 A P,←numSucc2973 A P j]
include P in
theorem rowPlusAdd(start:A.α)(j k:Nat):A.add (rowPlus A P start j) (num M k)=rowPlus A P start (j+k):=by
 unfold rowPlus;rw [add_assoc A C,←numAdd2973 A P]
include P in
theorem rowPlusLt(start T:A.α)(j k:Nat)(hj:j<k)(h:leP A (rowPlus A P start k) T):
 ltP A (rowPlus A P start j) T:=
 lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ _ (numeralLt A P j k hj)) h
include P in
theorem rowPlusLe(start T:A.α)(j k:Nat)(hj:j≤k)(h:leP A (rowPlus A P start k) T):
 leP A (rowPlus A P start j) T:=
 le_trans A C _ _ _ (add_mono_left A C _ _ _ (numMono2965 A P j k hj)) h

include P in
theorem actualFirstAppend(ρ:A.Env)(q b n T start e W F mx B:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hmx:leP A (num M 1) mx)
 (hEnd:leP A (rowPlus A P start 20) T)(hB:FirstBits A P B)
 (hf:CountFrame A P q b n T start (num M 28) (A.succ n) (num M 2) (appendBase3447 A mx n) mx n F (num M 1) (num M 1) A.zero W):
 AppendFrame A P q b n T (rowPlus A P start 20) (num M 20) (A.succ n) (num M 2) (A.add (appendBase3447 A mx n) (num M 15)) mx n F (num M 1) (num M 1) (num M 15) B A.zero A.zero W:=by
 have h6:=actualFirstSixPut A P ρ q b n T start e W F mx B ctx hmx (rowPlusLe A P start T 6 20 (by decide) hEnd) (openingBits A P B hB) hf
 have h7:=strokeBackFirst A P ρ q b n T (rowPlus A P start 6) e W F mx (num M 6) B ctx (rowPlusLt A P start T 6 20 (by decide) hEnd) hmx (numeralLt A P 0 6 (by decide)) h6
 rw [rowPlusSucc A P] at h7
 have h8:=strokeBackSecond A P ρ q b n T (rowPlus A P start 7) e W F mx (num M 6) B ctx (rowPlusLt A P start T 7 20 (by decide) hEnd) hmx (numeralLt A P 0 6 (by decide)) h7
 rw [rowPlusSucc A P] at h8
 have h9:=strokeBackMarker A P ρ q b n T (rowPlus A P start 8) e W F mx (num M 6) B ctx (rowPlusLt A P start T 8 20 (by decide) hEnd) hmx (numeralLt A P 0 6 (by decide)) h8
 rw [rowPlusSucc A P] at h9
 have h10:=strokeOne A P ρ q b n T (rowPlus A P start 9) e W F mx (num M 6) B ctx (rowPlusLt A P start T 9 20 (by decide) hEnd) hmx (numeralLt A P 0 6 (by decide)) h9
 rw [rowPlusSucc A P] at h10
 have h13:=strokeRun A P ρ q b n T (rowPlus A P start 10) e W F mx B ctx hmx (by rw [rowPlusAdd A P];exact rowPlusLe A P start T 13 20 (by decide) hEnd) (middleBits A P B hB) h10
 rw [rowPlusAdd A P] at h13
 have h14:=strokeDone A P ρ q b n T (rowPlus A P start 13) e W F mx (num M 9) B ctx (rowPlusLt A P start T 13 20 (by decide) hEnd) hmx (numeralLt A P 0 9 (by decide)) h13
 rw [rowPlusSucc A P] at h14
 have h20:=suffixRun A P ρ q b n T (rowPlus A P start 14) e W F mx B ctx hmx (by rw [rowPlusAdd A P];exact hEnd) (closeBits A P B hB) h14
 rw [rowPlusAdd A P] at h20
 exact h20

include P in
theorem markedFirstAppend(ρ:A.Env)(q b n T start e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hmx:leP A (num M 1) mx)
 (hEnd:leP A (rowPlus A P start 20) T)
 (hf:CountFrame A P q b n T start (num M 28) (A.succ n) (num M 2) (appendBase3447 A mx n) mx n F (num M 1) (num M 1) A.zero W):
 ∃B,(M).length B=A.succ (num M 15)∧(M).bit (num M 15) B∧FirstBits A P B∧
 AppendFrame A P q b n T (rowPlus A P start 20) (num M 20) (A.succ n) (num M 2) (A.add (appendBase3447 A mx n) (num M 15)) mx n F (num M 1) (num M 1) (num M 15) B A.zero A.zero W:=by
 obtain ⟨B,hl,hmark,hB⟩:=firstClauseWord3447 A P
 exact ⟨B,hl,hmark,hB,actualFirstAppend A P ρ q b n T start e W F mx B ctx hmx hEnd hB hf⟩
#print axioms openingBits
#print axioms middleBits
#print axioms closeBits
#print axioms rowPlusSucc
#print axioms rowPlusAdd
#print axioms rowPlusLt
#print axioms rowPlusLe
#print axioms actualFirstAppend
#print axioms markedFirstAppend
end ATG.PAResearch.A3449
