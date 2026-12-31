import StrokeLiteral3457
import UnitPattern3459
import AppendPreserve3447
import PutRun3449
import PutPrefix3449
namespace ATG.PAResearch.A3465
open ATG.PAResearch.A3457 ATG.PAResearch.A3449
open ATG.PAResearch.A3441
open ATG.PAResearch.A3433
open ATG.PAResearch.A3425
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open ATG.PAResearch.Z3459
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3463
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C














-- All numeric offsets, query, scratch and output arbitrary internal.
-- Only the length of this PUT subroutine is an exterior finite constant.
include P in
theorem unitPutRun(ρ:A.Env)(q b n T start e W F mx K U c a0 B h0 out:A.α)(len:Nat)(state:Nat→Nat)
 (ctx:WidthCtx A P ρ q b n T e W F)(hc:leP A c mx)(hout:leP A out T)
 (hEnd:leP A (A.add start (num M len)) T)
 (hMap:∀j,j<len→putDest (state j)=state (j+1)∧28≤state j∧state j≤42)
 (hBits:∀j,j<len→(if (M).bit (A.add a0 (num M j)) B then num M 1 else A.zero)=num M (putBit (state j)))
 (hf:AppendFrame A P q b n T start (num M (state 0)) (A.succ n) h0 (A.add (appendBase3447 A mx K) a0) mx K U c c a0 B A.zero out W):
 ∀j:Nat,j≤len→AppendFrame A P q b n T (A.add start (num M j)) (num M (state j)) (A.succ n) h0 (A.add (appendBase3447 A mx K) (A.add a0 (num M j))) mx K U c c (A.add a0 (num M j)) B A.zero out W:=by
 intro j
 induction j with
 | zero =>
   intro _;simpa only [show num M 0=A.zero by rfl,(C).add0] using hf
 | succ j ih =>
   intro hj
   have hlt:j<len:=by omega
   obtain ⟨hd,hs,hs'⟩:=hMap j hlt
   have ht:ltP A (A.add start (num M j)) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ _ (numeralLt A P j len hlt)) hEnd
   have hh:=putAnyOut A P ρ q b n T (A.add start (num M j)) e W F mx K U c (A.add a0 (num M j)) B h0 out (state j)
    ctx ht hout hc hs hs' (hBits j hlt) (ih (by omega))
   rw [hd,shiftedSucc2989 A P,←(C).addS a0,←numSucc2973 A P j] at hh
   exact hh

theorem openMap(j:Nat)(hj:j<6):putDest (clausePrefixState j)=clausePrefixState (j+1)∧28≤clausePrefixState j∧clausePrefixState j≤42:=by
 obtain ⟨h,_,hlo,hhi⟩:=prefixPutMap j hj;exact ⟨h,hlo,hhi⟩

include P in
theorem unitOpenRun(ρ:A.Env)(q b n T start e W F mx K U v B out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hc:leP A (A.succ v) mx)(hout:leP A out T)
 (hEnd:leP A (A.add start (num M 6)) T)(hB:UnitWord3459 A P v A.zero B)
 (hf:CountFrame A P q b n T start (num M 28) (A.succ n) (A.succ (A.succ v)) (appendBase3447 A mx K) mx K U (A.succ v) (A.succ v) out W):
 AppendFrame A P q b n T (A.add start (num M 6)) (num M 18) (A.succ n) (A.succ (A.succ v)) (A.add (appendBase3447 A mx K) (num M 6)) mx K U (A.succ v) (A.succ v) (num M 6) B A.zero out W:=by
 have hbits(j:Nat)(hj:j<6):
     (if (M).bit (A.add A.zero (num M j)) B then num M 1 else A.zero)=num M (putBit (clausePrefixState j)):=by
   rw [zero_add A C,(prefixPutMap j hj).2.1,unitOpening3459 A P v A.zero B hB (Or.inl rfl) j hj]
   interval_cases j <;> simp [clausePrefixBit,show num M 0=A.zero by rfl]
 have h0:AppendFrame A P q b n T start (num M (clausePrefixState 0)) (A.succ n) (A.succ (A.succ v)) (A.add (appendBase3447 A mx K) A.zero) mx K U (A.succ v) (A.succ v) A.zero B A.zero out W:=by
   rw [(C).add0]
   exact (countToAppend3447 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ B _ _).mp hf
 have hh:=unitPutRun A P ρ q b n T start e W F mx K U (A.succ v) A.zero B (A.succ (A.succ v)) out 6 clausePrefixState ctx hc hout hEnd openMap hbits h0 6 (by decide)
 simpa only [zero_add A C] using hh

include P in
theorem unitStrokeBits(v B j:A.α)(hB:UnitWord3459 A P v A.zero B)(hj:ltP A j (A.succ v)):
 (M).bit (strokeOffset A P j) B∧¬(M).bit (A.succ (strokeOffset A P j)) B∧¬(M).bit (A.succ (A.succ (strokeOffset A P j))) B:=by
 have h0:=unitStroke3459 A P v A.zero B j hB hj 0 (by decide)
 have h1:=unitStroke3459 A P v A.zero B j hB hj 1 (by decide)
 have h2:=unitStroke3459 A P v A.zero B j hB hj 2 (by decide)
 rw [show num M 0=A.zero by rfl,(C).add0,mul_comm A C (num M 3) j] at h0
 rw [numOneSucc A P,(C).addS,(C).addS,(C).add0,mul_comm A C (num M 3) j] at h1
 rw [numTwoSucc A P,numOneSucc A P,(C).addS,(C).addS,(C).addS,(C).addS,(C).add0,mul_comm A C (num M 3) j] at h2
 exact ⟨h0.mpr rfl,fun h=>by have :=h1.mp h;omega,fun h=>by have :=h2.mp h;omega⟩

include P in
theorem unitSuffixBits(v B:A.α)(hB:UnitWord3459 A P v A.zero B)(j:Nat)(hj:j<6):
 (if (M).bit (A.add (strokeOffset A P (A.succ v)) (num M j)) B then num M 1 else A.zero)=num M (putBit (suffixRunState j)):=by
 have he: A.add (strokeOffset A P (A.succ v)) (num M j)=A.add (num M 6) (A.add (A.mul (num M 3) (A.succ v)) (num M j)):=by unfold strokeOffset;rw [add_assoc A C,mul_comm A C (A.succ v) (num M 3)]
 rw [he]
 interval_cases j
 · rw [unitTermBits3459 A P v A.zero B hB 0 (by decide)];simp [putBit,suffixRunState]
 · rw [unitTermBits3459 A P v A.zero B hB 1 (by decide)];simp [putBit,suffixRunState,show num M 0=A.zero by rfl]
 · rw [unitTermBits3459 A P v A.zero B hB 2 (by decide)];simp [putBit,suffixRunState]
 · rw [unitCloseBits3459 A P v A.zero B hB 0 (by decide)];simp [putBit,suffixRunState,show num M 0=A.zero by rfl]
 · rw [unitCloseBits3459 A P v A.zero B hB 1 (by decide)];simp [putBit,suffixRunState,show num M 0=A.zero by rfl]
 · rw [unitCloseBits3459 A P v A.zero B hB 2 (by decide)];simp [putBit,suffixRunState]
include P in
theorem unitCloseRun(ρ:A.Env)(q b n T start e W F mx K U v B out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hc:leP A (A.succ v) mx)(hout:leP A out T)
 (hEnd:leP A (A.add start (num M 6)) T)(hB:UnitWord3459 A P v A.zero B)
 (hf:AppendFrame A P q b n T start (num M 37) (A.succ n) (A.succ (A.succ v)) (A.add (appendBase3447 A mx K) (strokeOffset A P (A.succ v))) mx K U (A.succ v) (A.succ v) (strokeOffset A P (A.succ v)) B A.zero out W):
 AppendFrame A P q b n T (A.add start (num M 6)) (num M 20) (A.succ n) (A.succ (A.succ v)) (A.add (appendBase3447 A mx K) (A.add (strokeOffset A P (A.succ v)) (num M 6))) mx K U (A.succ v) (A.succ v) (A.add (strokeOffset A P (A.succ v)) (num M 6)) B A.zero out W:=
 unitPutRun A P ρ q b n T start e W F mx K U (A.succ v) (strokeOffset A P (A.succ v)) B (A.succ (A.succ v)) out 6 suffixRunState ctx hc hout hEnd suffixRunMap (unitSuffixBits A P v B hB) hf 6 (by decide)

#print axioms unitPutRun
#print axioms openMap
#print axioms unitOpenRun
#print axioms unitStrokeBits
#print axioms unitSuffixBits
#print axioms unitCloseRun
end ATG.PAResearch.A3465
