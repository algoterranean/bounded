import UnitPut3465
import ScratchAll3465
import SealWipeAll3463
namespace ATG.PAResearch.A3465
open ATG.PAResearch.A3457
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
open ATG.PAResearch.ROOT3463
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















noncomputable def unitOpenTime(start:A.α):A.α:=A.add start (num M 6)
noncomputable def unitStrokeStart(start c:A.α):A.α:=A.succ (A.add (unitOpenTime A P start) (A.succ c))
noncomputable def unitStrokeEnd(start c:A.α):A.α:=strokeRow A P (unitStrokeStart A P start c) c
noncomputable def unitSuffixStart(start c:A.α):A.α:=A.succ (unitStrokeEnd A P start c)
noncomputable def unitAppendTime(start c:A.α):A.α:=A.add (unitSuffixStart A P start c) (num M 6)

include P in
theorem unitAppendPay(start c T:A.α)(h:leP A (unitAppendTime A P start c) T):
 leP A (unitOpenTime A P start) T∧ltP A (A.add (unitOpenTime A P start) (A.succ c)) T∧
 leP A (unitStrokeEnd A P start c) T∧ltP A (unitStrokeEnd A P start c) T:=by
 have hs:leP A (unitSuffixStart A P start c) T:=le_trans A C _ _ _ (add_ge_left A _ _) h
 have he:ltP A (unitStrokeEnd A P start c) T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) hs
 have hst:leP A (unitStrokeStart A P start c) T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ he)
 have hr:ltP A (A.add (unitOpenTime A P start) (A.succ c)) T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) hst
 exact ⟨le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hr),hr,lt_le A _ _ he,he⟩
include P in
theorem unitAppendLength(v:A.α):A.add (strokeOffset A P (A.succ v)) (num M 6)=unitLength3459 A P v:=by
 rw [unitLengthStrokes3459 A P];unfold strokeOffset
 rw [add_comm A C (num M 6) (A.mul (A.succ v) (num M 3)),add_assoc A C,←numAdd2973 A P,mul_comm A C (A.succ v) (num M 3)]
include P in
theorem unitLastBit(v B:A.α)(hB:UnitWord3459 A P v A.zero B):
 (M).bit (A.add (strokeOffset A P (A.succ v)) (num M 5)) B:=by
 have he:A.add (strokeOffset A P (A.succ v)) (num M 5)=A.add (num M 6) (A.add (A.mul (num M 3) (A.succ v)) (num M (3+2))):=by
   unfold strokeOffset;rw [add_assoc A C,mul_comm A C (A.succ v) (num M 3)]
 rw [he];exact (unitCloseBits3459 A P v A.zero B hB 2 (by decide)).mpr rfl
include P in
theorem unitLengthSucc(v:A.α):unitLength3459 A P v=A.succ (A.add (strokeOffset A P (A.succ v)) (num M 5)):=by
 rw [←unitAppendLength A P v,numSucc2973 A P 5,(C).addS]

include P in
theorem actualUnitAppend(ρ:A.Env)(q b n T start e W F mx K U v B out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hc:leP A (A.succ v) mx)(hout:leP A out T)
 (hEnd:leP A (unitAppendTime A P start (A.succ v)) T)(hB:UnitWord3459 A P v A.zero B)
 (hf:CountFrame A P q b n T start (num M 28) (A.succ n) (A.succ (A.succ v)) (appendBase3447 A mx K) mx K U (A.succ v) (A.succ v) out W):
 AppendFrame A P q b n T (unitAppendTime A P start (A.succ v)) (num M 20) (A.succ n) (A.succ (A.succ v)) (A.add (appendBase3447 A mx K) (unitLength3459 A P v)) mx K U (A.succ v) (A.succ v) (unitLength3459 A P v) B A.zero out W:=by
 let c:=A.succ v
 obtain ⟨hp1,hp2,hp3,hp4⟩:=unitAppendPay A P start c T hEnd
 have h18:=unitOpenRun A P ρ q b n T start e W F mx K U v B out ctx hc hout hp1 hB hf
 have h19:=scratchExit A P ρ q b n T (unitOpenTime A P start) e W F mx K U c (num M 6) B out (A.succ c) ctx hp2 hc hout (numeralLt A P 0 6 (by decide)) h18
 have hstroke:=strokeAll A P ρ q b n T (unitStrokeStart A P start c) e W F mx K U c B out ctx hc hout hp3 (fun j hj=>unitStrokeBits A P v B j hB hj) h19 c (le_refl A C _)
 unfold StrokeCore at hstroke
 have ha:ltP A A.zero (strokeOffset A P c):=lt_le_trans A C _ _ _ (numeralLt A P 0 6 (by decide)) (add_ge_left A _ _)
 have h37:=strokeDoneOut A P ρ q b n T (unitStrokeEnd A P start c) e W F mx K U c (strokeOffset A P c) B out ctx hp4 hc hout ha hstroke
 rw [scEq3005 A P] at h37
 have h20:=unitCloseRun A P ρ q b n T (unitSuffixStart A P start c) e W F mx K U v B out ctx hc hout hEnd hB h37
 rw [unitAppendLength A P v] at h20
 exact h20
include P in
theorem markedUnitAppend(ρ:A.Env)(q b n T start e W F mx K U v out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hc:leP A (A.succ v) mx)(hout:leP A out T)
 (hEnd:leP A (unitAppendTime A P start (A.succ v)) T)
 (hf:CountFrame A P q b n T start (num M 28) (A.succ n) (A.succ (A.succ v)) (appendBase3447 A mx K) mx K U (A.succ v) (A.succ v) out W):
 ∃B,UnitWord3459 A P v A.zero B∧AppendFrame A P q b n T (unitAppendTime A P start (A.succ v)) (num M 20) (A.succ n) (A.succ (A.succ v)) (A.add (appendBase3447 A mx K) (unitLength3459 A P v)) mx K U (A.succ v) (A.succ v) (unitLength3459 A P v) B A.zero out W:=by
 obtain ⟨B,hB⟩:=actualUnitWord3459 A P v A.zero (Or.inl rfl)
 exact ⟨B,hB,actualUnitAppend A P ρ q b n T start e W F mx K U v B out ctx hc hout hEnd hB hf⟩

#print axioms unitAppendPay
#print axioms unitAppendLength
#print axioms unitLastBit
#print axioms unitLengthSucc
#print axioms actualUnitAppend
#print axioms markedUnitAppend
end ATG.PAResearch.A3465
