import WidthSyntax3514
import CarryAll3506
namespace ATG.PAResearch.L3514
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3346
open ATG.PAResearch.L3402 ATG.PAResearch.L3386 ATG.PAResearch.L3394 ATG.PAResearch.L3506 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3245 ATG.PAResearch.L3410 ATG.PAResearch.L3434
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
local notation "J" => num M 3

local notation "K" => num M 2

-- Actual selected state and candidate trit at each row of the paid
-- segment, plus verified finite table echo action. No assumed width
-- invariant at later rows.
def WidthQuiet3514(raw:List Bool)(q b:Nat)(n T row W:A.α):Prop:=
 ∃s tr:Nat, s<q∧StdWidthEcho3514 raw q b s tr∧
   (M).bit (stateAtI M (num M q) (num M b) n T row (num M s)) W∧
   ∃p,leP A p T∧(M).bit (headAtI M (num M q) (num M b) n T row K p) W∧
      pairAtI M W (cellAtI M (num M q) (num M b) n T row K p) (num M tr)

include P in
theorem widthSegment3514(raw:List Bool)(q b:Nat)
 (n T start L W F h:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start L) T)(hB:leP A h T)
 (hQuiet:∀k,ltP A k L→WidthQuiet3514 A P raw q b n T (A.add start k) W)
 (hHead:(M).bit (headAtI M (num M q) (num M b) n T start J h) W):
 WidthStable3514 A P (num M q) (num M b) n T start (A.add start L) W h:=by
 let ρ:=widthStableEnv3514 A L (num M q) (num M b) n T start W h
 have hb:feval E (Arithmetic.push A.zero ρ) widthStableD3514:=
  (widthStableExact3514 A P _ _ _ _ _ _ _ _ _).mpr (fun _=>by rw [(C).add0];exact ⟨hHead,fun _ _=>⟨Iff.rfl,Iff.rfl⟩⟩)
 have hs(k:A.α)(hPrev:feval E (Arithmetic.push k ρ) widthStableD3514):
     feval E (Arithmetic.push (A.succ k) ρ) widthStableD3514:=by
   apply (widthStableExact3514 A P _ _ _ _ _ _ _ _ _).mpr;intro hk
   have hlt:ltP A k L:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   obtain ⟨hOld,hEq⟩:=(widthStableExact3514 A P _ _ _ _ _ _ _ _ _).mp hPrev (lt_le A _ _ hlt)
   obtain ⟨s,tr,hs,hTable,hSt,p,hp,hh,hRead⟩:=hQuiet k hlt
   obtain ⟨hNew,hKeep⟩:=widthEcho3514 A P raw q b s tr hs n T (A.add start k) h p W F
     hTrace hi hB hSt hOld hh hRead hp hTable
   rw [shiftedSucc2989 A P start k] at hNew hKeep
   exact ⟨hNew,fun j hj=>⟨(hEq j hj).1.trans (hKeep j hj).1,(hEq j hj).2.trans (hKeep j hj).2⟩⟩
 exact (widthStableExact3514 A P _ _ _ _ _ _ _ _ _).mp
    (expanded_induction A C widthStableD3514 ρ hb hs L) (le_refl A C _)

-- Actual Measured3394 is preserved by the cell equality, independently
-- of whether the width cursor itself remains unchanged.
include P in
theorem measuredTransport3514(q b n T i row W:A.α)
 (hBound:leP A (sc M n) T)
 (hEq:∀p,leP A p T→
   ((M).bit (cellAtI M q b n T i J p) W↔(M).bit (cellAtI M q b n T row J p) W)∧
   ((M).bit (sc M (cellAtI M q b n T i J p)) W↔(M).bit (sc M (cellAtI M q b n T row J p)) W))
 (hMeasure:Measured3394 A P q b n T i n W):
 Measured3394 A P q b n T row n W:=by
 have hBound':leP A (A.succ n) T:=by simpa only [scEq3005 A P] using hBound
 have hZ:=hEq A.zero (zero_le A C _)
 have hN:=hEq (A.succ n) hBound'
 refine ⟨fun p hp=>?_,⟨hZ.1.mp hMeasure.2.1.1,fun hh=>hMeasure.2.1.2 (hZ.2.mpr hh)⟩,
    ⟨hN.1.mp hMeasure.2.2.1,fun hh=>hMeasure.2.2.2 (hN.2.mpr hh)⟩⟩
 have hP:leP A (A.succ p) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp)
   (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hBound')
 have h:=hEq (A.succ p) hP
 exact ⟨fun hh=>(hMeasure.1 p hp).1 (h.1.mpr hh),h.2.mp (hMeasure.1 p hp).2⟩

-- The physical carry prefix always has selected candidate trit1,
-- therefore the general quiet lemma gives width/head stability
-- without asking for future frames.
include P in
theorem carryWidthStable3514(raw:List Bool)(q b:Nat)(hq:22<q)
 (n T start ip W F x width limit:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start limit) T)(hWidth:leP A (sc M width) T)(hip:leP A ip (sc M n))
 (hLimit:leP A limit width)(hOnes:∀k,ltP A k limit→(M).bit k x)
 (hBase:CarryFrame3506 A P (num M q) (num M b) n T start W x width A.zero ip)
 (hHead:(M).bit (headAtI M (num M q) (num M b) n T start J width) W)
 (hTable:StdCarryOne3506 raw q b)(hEcho:StdWidthEcho3514 raw q b 22 1):
 WidthStable3514 A P (num M q) (num M b) n T start (A.add start limit) W width:=by
 have hW:leP A width T:=le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hWidth
 apply widthSegment3514 A P raw q b n T start limit W F width hTrace hEnd hW _ hHead
 intro k hk
 have hK:ltP A k width:=lt_le_trans A C _ _ _ hk hLimit
 have hRow:leP A (A.add start k) T:=le_trans A C _ _ _ (lt_le A _ _ (add_lt_mono_left A C _ _ start hk)) hEnd
 have hF:=carryAll3506 A P raw q b hq n T start ip W F x width k hTrace hRow hWidth hip
   (lt_le A _ _ hK) (fun j hj=>hOnes j (lt_trans A C _ _ _ hj hk)) hBase hTable
 have hP:leP A (sc M k) T:=by
   rw [scEq3005 A P] at hWidth ⊢
   exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hK)
      (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hWidth)
 exact ⟨22,1,hq,hEcho,hF.1,sc M k,hP,hF.2.2.1,carryActive3506 A P _ _ _ _ _ _ _ _ _ _ hF hK (hOnes k hk)⟩

#print axioms widthSegment3514
#print axioms measuredTransport3514
#print axioms carryWidthStable3514
end ATG.PAResearch.L3514
