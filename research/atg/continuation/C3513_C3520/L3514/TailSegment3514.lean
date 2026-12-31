import TailSyntax3514
import CarryAll3506
import RightAll3506
namespace ATG.PAResearch.L3514
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3346
open ATG.PAResearch.L3402 ATG.PAResearch.L3386 ATG.PAResearch.L3394 ATG.PAResearch.L3506 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3245
open ATG.PAResearch.L3362
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

-- The physical candidate work head stays on or below a represented
-- boundary; the entire strict tail beyond it stays unchanged.
def HeadBound3514(q b n T row W bound:A.α):Prop:=
 ∃state h,ltP A state q∧(M).bit (stateAtI M q b n T row state) W∧
   leP A h T∧leP A h bound∧(M).bit (headAtI M q b n T row J h) W
include P in
theorem tailSegment3514(raw:List Bool)(q b:Nat)
 (n T start L W F bound p:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start L) T)(hp:leP A p T)(hP:ltP A bound p)
 (hHead:∀k,ltP A k L→HeadBound3514 A P (num M q) (num M b) n T (A.add start k) W bound):
 TailEq3514 A P (num M q) (num M b) n T start (A.add start L) W p:=by
 let ρ:=tailEnv3514 A L (num M q) (num M b) n T start W p
 have hb:feval E (Arithmetic.push A.zero ρ) tailD3514:=
  (tailExact3514 A P _ _ _ _ _ _ _ _ _).mpr (fun _=>by rw [(C).add0];exact ⟨Iff.rfl,Iff.rfl⟩)
 have hs(k:A.α)(hPrev:feval E (Arithmetic.push k ρ) tailD3514):
     feval E (Arithmetic.push (A.succ k) ρ) tailD3514:=by
   apply (tailExact3514 A P _ _ _ _ _ _ _ _ _).mpr;intro hk
   have hlt:ltP A k L:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   obtain ⟨hOld,hEq⟩:=(tailExact3514 A P _ _ _ _ _ _ _ _ _).mp hPrev (lt_le A _ _ hlt)
   obtain ⟨s,h,hs,hSt,ho,hB,hH⟩:=hHead k hlt
   have hne:p≠h:=by
     intro he;subst p
     exact lt_irrefl A C h (le_lt_trans A C _ _ _ hB hP)
   have hKeep:=tailRow3514 A P raw q b n T (A.add start k) W F s h p hTrace hi hs hSt ho hp hne hH
   rw [shiftedSucc2989 A P start k] at hKeep
   exact ⟨hOld.trans hKeep.1,hEq.trans hKeep.2⟩
 exact (tailExact3514 A P _ _ _ _ _ _ _ _ _).mp
    (expanded_induction A C tailD3514 ρ hb hs L) (le_refl A C _)

def BlankTail3514(q b n T row W width:A.α):Prop:=
 ∀p,ltP A (sc M width) p→leP A p T→pairAtI M W (cellAtI M q b n T row J p) (num M 0)

include P in
theorem blankTailSegment3514(raw:List Bool)(q b:Nat)
 (n T start L W F width:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start L) T)
 (hHead:∀k,ltP A k L→HeadBound3514 A P (num M q) (num M b) n T (A.add start k) W (sc M width))
 (hBlank:BlankTail3514 A P (num M q) (num M b) n T start W width):
 BlankTail3514 A P (num M q) (num M b) n T (A.add start L) W width:=by
 intro p hP hp
 have h:=tailSegment3514 A P raw q b n T start L W F (sc M width) p hTrace hEnd hp hP hHead
 exact (pairTransport3245 A P W W _ _ _ h.1 h.2).mp (hBlank p hP hp)

-- No unknown intermediate frames for the actual carry prefix:
-- each earlier row is produced by the already-checked literal PA carry induction.
include P in
theorem carryBlank3514(raw:List Bool)(q b:Nat)(hq:22<q)
 (n T start ip W F x width limit:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start limit) T)(hWidth:leP A (sc M width) T)(hip:leP A ip (sc M n))
 (hLimit:leP A limit width)(hOnes:∀k,ltP A k limit→(M).bit k x)
 (hBase:CarryFrame3506 A P (num M q) (num M b) n T start W x width A.zero ip)
 (hBlank:BlankTail3514 A P (num M q) (num M b) n T start W width)
 (hTable:StdCarryOne3506 raw q b):
 BlankTail3514 A P (num M q) (num M b) n T (A.add start limit) W width:=by
 apply blankTailSegment3514 A P raw q b n T start limit W F width hTrace hEnd _ hBlank
 intro k hk
 have hK:ltP A k width:=lt_le_trans A C _ _ _ hk hLimit
 have hRow:leP A (A.add start k) T:=le_trans A C _ _ _ (lt_le A _ _ (add_lt_mono_left A C _ _ start hk)) hEnd
 have hF:=carryAll3506 A P raw q b hq n T start ip W F x width k hTrace hRow hWidth hip
   (lt_le A _ _ hK) (fun j hj=>hOnes j (lt_trans A C _ _ _ hj hk)) hBase hTable
 have hP:leP A (sc M k) (sc M width):=by
   simp only [scEq3005 A P]
   exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hK) (lt_le A _ _ (lt_self_succ A C _))
 exact ⟨num M 22,sc M k,numLt3362 A P 22 q hq,hF.1,le_trans A C _ _ _ hP hWidth,hP,hF.2.2.1⟩

#print axioms tailSegment3514
#print axioms blankTailSegment3514
#print axioms carryBlank3514
end ATG.PAResearch.L3514
