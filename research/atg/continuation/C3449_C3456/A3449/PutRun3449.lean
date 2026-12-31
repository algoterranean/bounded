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












-- A fixed exterior contiguous native PUT run; bit offset and length are
-- exterior constants but all physical fields/row/time are arbitrary internal.
include P in
theorem putRun(ρ:A.Env)(q b n T start e W F mx B:A.α)(off len:Nat)(state:Nat→Nat)
 (ctx:WidthCtx A P ρ q b n T e W F)(hmx:leP A (num M 1) mx)
 (hEnd:leP A (A.add start (num M len)) T)
 (hMap:∀j,j<len→putDest (state j)=state (j+1)∧28≤state j∧state j≤42)
 (hBits:∀j,j<len→(if (M).bit (num M (off+j)) B then num M 1 else A.zero)=num M (putBit (state j)))
 (hf:AppendFrame A P q b n T start (num M (state 0)) (A.succ n) (num M 2) (A.add (appendBase3447 A mx n) (num M off)) mx n F (num M 1) (num M 1) (num M off) B A.zero A.zero W):
 ∀j:Nat,j≤len→AppendFrame A P q b n T (A.add start (num M j)) (num M (state j)) (A.succ n) (num M 2) (A.add (appendBase3447 A mx n) (num M (off+j))) mx n F (num M 1) (num M 1) (num M (off+j)) B A.zero A.zero W:=by
 intro j
 induction j with
 | zero =>
   intro _;simpa only [show num M 0=A.zero by rfl,(C).add0,Nat.add_zero] using hf
 | succ j ih =>
   intro hj
   have hj':j<len:=by omega
   obtain ⟨hd,hs,hs'⟩:=hMap j hj'
   have ht:ltP A (A.add start (num M j)) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ _ (numeralLt A P j len hj')) hEnd
   have hw:widthCell A P (num M 1) (num M 2)=num M 0:=by rw [numTwoSucc A P];exact widthCellBlank A P _
   have hRead:=appendEndRead3447 A P mx n F (num M 1) (num M 1) (num M (off+j)) B hmx
   obtain ⟨v,hv,hr⟩:∃v:Nat,v<3∧AppendV A P mx n F (num M 1) (num M 1) (num M (off+j)) B A.zero (num M 1) (A.add (appendBase3447 A mx n) (num M (off+j)))=num M v:=by
     by_cases hz:num M (off+j)=A.zero
     · exact ⟨2,by decide,by simpa [hz] using hRead⟩
     · exact ⟨0,by decide,by simpa [hz] using hRead⟩
   have hh:=putPhysical A P ρ q b n T (A.add start (num M j)) e W F mx n (num M 1) (num M 1) (num M (off+j)) B (num M 2) (state j) 0 v ctx ht hs hs' (by decide) hv hw hr (hBits j hj') (ih (by omega))
   rw [hd,shiftedSucc2989 A P,←numSucc2973 A P j,←numSucc2973 A P (off+j)] at hh
   exact hh
def strokeRunState(j:Nat):Nat:=if j=3 then 19 else 34+j
def suffixRunState(j:Nat):Nat:=if j=6 then 20 else 37+j
theorem strokeRunMap(j:Nat)(hj:j<3):putDest (strokeRunState j)=strokeRunState (j+1)∧28≤strokeRunState j∧strokeRunState j≤42:=by
 interval_cases j <;> unfold strokeRunState putDest <;> decide
theorem suffixRunMap(j:Nat)(hj:j<6):putDest (suffixRunState j)=suffixRunState (j+1)∧28≤suffixRunState j∧suffixRunState j≤42:=by
 interval_cases j <;> unfold suffixRunState putDest <;> decide
include P in
theorem strokeRun(ρ:A.Env)(q b n T start e W F mx B:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hmx:leP A (num M 1) mx)(hEnd:leP A (A.add start (num M 3)) T)
 (hBits:∀j:Nat,j<3→(if (M).bit (num M (6+j)) B then num M 1 else A.zero)=num M (putBit (strokeRunState j)))
 (hf:AppendFrame A P q b n T start (num M 34) (A.succ n) (num M 2) (A.add (appendBase3447 A mx n) (num M 6)) mx n F (num M 1) (num M 1) (num M 6) B A.zero A.zero W):
 AppendFrame A P q b n T (A.add start (num M 3)) (num M 19) (A.succ n) (num M 2) (A.add (appendBase3447 A mx n) (num M 9)) mx n F (num M 1) (num M 1) (num M 9) B A.zero A.zero W:=
 putRun A P ρ q b n T start e W F mx B 6 3 strokeRunState ctx hmx hEnd strokeRunMap hBits hf 3 (by decide)
include P in
theorem suffixRun(ρ:A.Env)(q b n T start e W F mx B:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hmx:leP A (num M 1) mx)(hEnd:leP A (A.add start (num M 6)) T)
 (hBits:∀j:Nat,j<6→(if (M).bit (num M (9+j)) B then num M 1 else A.zero)=num M (putBit (suffixRunState j)))
 (hf:AppendFrame A P q b n T start (num M 37) (A.succ n) (num M 2) (A.add (appendBase3447 A mx n) (num M 9)) mx n F (num M 1) (num M 1) (num M 9) B A.zero A.zero W):
 AppendFrame A P q b n T (A.add start (num M 6)) (num M 20) (A.succ n) (num M 2) (A.add (appendBase3447 A mx n) (num M 15)) mx n F (num M 1) (num M 1) (num M 15) B A.zero A.zero W:=
 putRun A P ρ q b n T start e W F mx B 9 6 suffixRunState ctx hmx hEnd suffixRunMap hBits hf 6 (by decide)
#print axioms putRun
#print axioms strokeRunMap
#print axioms suffixRunMap
#print axioms strokeRun
#print axioms suffixRun
end ATG.PAResearch.A3449
