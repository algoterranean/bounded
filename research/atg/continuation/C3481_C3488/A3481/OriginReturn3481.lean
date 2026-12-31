import OriginClear3481
import FlipSweep3473
import OutputPrefixInduct3463
namespace ATG.PAResearch.A3481
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.PAResearch.A3377 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.A3473
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3463
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Non-left virtual input origin clear moves query left once. Current
-- query head is exactly data or right delimiter, established with
-- old merged query length, not a supplied read assumption.
include P in
theorem originEnterQrew3481(q0 b0 E0 R0 n T i e W F mx K U r a B out L:A.α)
 (side:Fin 3)(sg:Nat)
 (ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F)(hside:side.val≠0)(hsg:sg<2)(ht:ltP A i T)(ho:leP A out T)
 (hr:leP A r mx)(hL:leP A L (A.add K a))
 (hf:OriginFrame3481 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i
   (originState3481 A P q0 side.val sg) (A.succ (A.add (A.succ mx) L)) mx K U r a B out W):
 ClearFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (A.succ i)
  (qrewState3481 A P q0 sg) (A.succ n) (A.add (A.succ mx) L) mx K U r a B out W:=by
 have hpos:A.add (queryBase3431 A mx) L=A.succ (A.add (A.succ mx) L):=by rw [queryBase3431,succ_add A C]
 rcases (L2525.le_lt_or_eq A C L (A.add K a)).mp hL with hlt|heq
 · have hd:=clearMergedData3455 A P mx K U r a B L hr hlt
   rw [hpos] at hd
   rcases hd with hd0|hd1
   · exact originRewStep3481 A P q0 b0 E0 R0 n T i e W F mx K U r a B out _ side sg 0 ctx hside hsg (by decide) ht ho hd0 hf
   · exact originRewStep3481 A P q0 b0 E0 R0 n T i e W F mx K U r a B out _ side sg 1 ctx hside hsg (by decide) ht ho hd1 hf
 · have hm:=flipRightMarker3473 A P mx K U r a B
   rw [←heq,hpos] at hm
   exact originRewStep3481 A P q0 b0 E0 R0 n T i e W F mx K U r a B out _ side sg 2 ctx hside hsg (by decide) ht ho hm hf

def originReturnTime3481(start L:A.α):A.α:=qrewTime3481 A (A.succ start) L
include P in
theorem originReturn3481(q0 b0 E0 R0 n T start e W F mx K U r a B out L:A.α)
 (side:Fin 3)(sg:Nat)
 (ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F)(hside:side.val≠0)(hsg:sg<2)
 (hEnd:leP A (originReturnTime3481 A start L) T)(ho:leP A out T)(hr:leP A r mx)(hL:leP A L (A.add K a))
 (hf:OriginFrame3481 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T start
  (originState3481 A P q0 side.val sg) (A.succ (A.add (A.succ mx) L)) mx K U r a B out W):
 Returned3481 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (originReturnTime3481 A start L)
  mx K U r a B out W sg∧
 (∀j,ltP A j out→((M).bit (sOutBit M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T start j) W↔
  (M).bit (sOutBit M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (originReturnTime3481 A start L) j) W)):=by
 have hlt:ltP A (A.add (A.succ start) L) T:=(succ_le_lt A C _ _).mp hEnd
 have ht:ltP A start T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hlt))
 have hx:=originEnterQrew3481 A P q0 b0 E0 R0 n T start e W F mx K U r a B out L side sg ctx hside hsg ht ho hr hL hf
 have home:=actualQrewReturn3481 A P q0 b0 E0 R0 n T (A.succ start) e W F mx K U r a B out L sg ctx hsg hEnd ho hr hL hx
 refine ⟨home.1,?_⟩
 have het:A.add start (A.succ (A.succ L))=originReturnTime3481 A start L:=by
   unfold originReturnTime3481 qrewTime3481
   rw [(C).addS,(C).addS,succ_add A C]
 have hp:leP A (A.add start (A.succ (A.succ L))) T:=by rw [het];exact hEnd
 obtain ⟨_,_,_,_,hb⟩:=outputPrefixEnd3463 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T start out W
  (A.succ (A.succ L)) e F ctx.body hp ho hf.2
 rw [het] at hb;exact hb


include P in
theorem originLeftPrefix3481(q0 b0 E0 R0 n T i e W F mx K U r a B out:A.α)(sg:Nat)
 (ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F)(hsg:sg<2)(ht:ltP A i T)(ho:leP A out T)(hr:leP A r mx)
 (hf:OriginFrame3481 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i
  (originState3481 A P q0 0 sg) (A.succ mx) mx K U r a B out W):
 Returned3481 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (A.succ i)
   mx K U r a B out W sg∧
 (∀j,ltP A j out→((M).bit (sOutBit M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i j) W↔
  (M).bit (sOutBit M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (A.succ i) j) W)):=by
 refine ⟨originLeftReturn3481 A P q0 b0 E0 R0 n T i e W F mx K U r a B out sg ctx hsg ht ho hr hf,?_⟩
 have hp:leP A (A.add i (A.succ A.zero)) T:=by
   rw [(C).addS,(C).add0];exact (succ_le_lt A C _ _).mpr ht
 obtain ⟨_,_,_,_,hb⟩:=outputPrefixEnd3463 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i out W
   (A.succ A.zero) e F ctx.body hp ho hf.2
 rw [(C).addS,(C).add0] at hb;exact hb

#print axioms originEnterQrew3481
#print axioms originReturn3481
#print axioms originLeftPrefix3481
end ATG.PAResearch.A3481
