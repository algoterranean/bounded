import CapConsume3522
namespace ATG.PAResearch.L3522
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3338 ATG.PAResearch.L3378 ATG.PAResearch.L3346
open ATG.PAResearch.L3402 ATG.PAResearch.L3386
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
local notation "J" => num M 4

include P in
theorem capTapeTransport3522(q b n T origin row W total remain state ip h:A.α)
 (hSize:leP A (sc M total) T)
 (hTape:CapTape3522 A P q b n T origin W total remain)
 (hEcho:CapEcho3522 A P q b n T origin row W state ip h):
 CapTape3522 A P q b n T row W total remain:=by
 have hTotal:leP A total T:=le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hSize
 have hh(p:A.α)(hp:leP A p T)(tr:A.α):pairAtI M W (cellAtI M q b n T origin J p) tr→pairAtI M W (cellAtI M q b n T row J p) tr:=
  (pairTransport3245 A P W W _ _ _ (hEcho.2.2.2 p hp).1 (hEcho.2.2.2 p hp).2).mp
 exact ⟨hh _ (zero_le A C _) _ hTape.1,hh _ hSize _ hTape.2.1,
  fun p hp hpt=>⟨fun hr=>hh _ (le_trans A C _ _ _ hpt hTotal) _ ((hTape.2.2 p hp hpt).1 hr),
                 fun hr=>hh _ (le_trans A C _ _ _ hpt hTotal) _ ((hTape.2.2 p hp hpt).2 hr)⟩⟩

-- Consume exact rightmost remaining paid one in state10, and
-- establish the new count in the actual cap tape. No receipt oracle.
include P in
theorem capPivot3522(raw:List Bool)(q b:Nat)(hq:14<q)
 (n T i W F ip total pred:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A i T)(hip:leP A ip (sc M n))(hSize:leP A (sc M total) T)
 (hRemain:leP A (A.succ pred) total)
 (hTape:CapTape3522 A P (num M q) (num M b) n T i W total (A.succ pred))
 (hBase:CapEcho3522 A P (num M q) (num M b) n T i i W (num M 10) ip (A.succ pred))
 (hTable:StdCapConsume3522 raw q b):
 (M).bit (stateAtI M (num M q) (num M b) n T (sc M i) (num M 12)) W∧
 (M).bit (inputAtI M (num M q) (num M b) n T (sc M i) ip) W∧
 (M).bit (headAtI M (num M q) (num M b) n T (sc M i) J (sc M (A.succ pred))) W∧
 CapTape3522 A P (num M q) (num M b) n T (sc M i) W total pred:=by
 have hTotal:leP A total T:=le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hSize
 have hBound:leP A (A.succ pred) T:=le_trans A C _ _ _ hRemain hTotal
 have hPos:ltP A A.zero (A.succ pred):=succ_pos A C _
 have hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i J (A.succ pred)) (num M 1):=
  (hTape.2.2 _ hPos hRemain).1 (le_refl A C _)
 obtain ⟨hs,hin,hh,_,hw,hKeep⟩:=capStep3522 A P raw q b 10 1 12 0 2 (by omega) (by omega) n T i
  (A.succ pred) (sc M (A.succ pred)) ip W F hTrace hi hBound hip hBase.1 hBase.2.1 hBase.2.2.1 hRead hTable.2.2.1
  (Or.inr (Or.inr ⟨rfl,rfl⟩))
 have hz:A.zero≠A.succ pred:=fun he=>((strictPA3085 A P _ _).mpr hPos).2 he
 have hr:sc M total≠A.succ pred:=by
  intro he
  have hlt:ltP A total (A.succ pred):=by rw [←he,scEq3005 A P];exact lt_self_succ A C _
  exact lt_irrefl A C _ (lt_le_trans A C _ _ _ hlt hRemain)
 have hK0:=hKeep _ (zero_le A C _) hz
 have hKR:=hKeep _ hSize hr
 refine ⟨hs,hin,hh,(pairTransport3245 A P W W _ _ _ hK0.1 hK0.2).mp hTape.1,
   (pairTransport3245 A P W W _ _ _ hKR.1 hKR.2).mp hTape.2.1,?_⟩
 intro p hp hpt
 have hpT:leP A p T:=le_trans A C _ _ _ hpt hTotal
 by_cases he:p=A.succ pred
 · subst p
   exact ⟨fun h=>False.elim (lt_irrefl A C pred (lt_le_trans A C _ _ _ (lt_self_succ A C _) h)),fun _=>hw⟩
 · have hK:=hKeep p hpT he
   refine ⟨fun h=>?_,fun h=>?_⟩
   · have hOld:leP A p (A.succ pred):=le_trans A C _ _ _ h (lt_le A _ _ (lt_self_succ A C _))
     exact (pairTransport3245 A P W W _ _ _ hK.1 hK.2).mp ((hTape.2.2 p hp hpt).1 hOld)
   · have hOld:ltP A (A.succ pred) p:=(strictPA3085 A P _ _).mp ⟨(succ_le_lt A C _ _).mpr h,Ne.symm he⟩
     exact (pairTransport3245 A P W W _ _ _ hK.1 hK.2).mp ((hTape.2.2 p hp hpt).2 hOld)

#print axioms capTapeTransport3522
#print axioms capPivot3522
end ATG.PAResearch.L3522
