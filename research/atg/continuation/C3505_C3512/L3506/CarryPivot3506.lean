import CarryAll3506
namespace ATG.PAResearch.L3506
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3498 ATG.PAResearch.L3402 ATG.PAResearch.L3386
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

def StdCarryZero3506(raw:List Bool)(q b:Nat):Prop:=
 ∀a:Nat,a≤3→StdVerifyRow3410 raw q b 22 a 0 27 1 2 1

-- The physical pivot writes the same next-candidate bits that
-- actual PA successor arithmetic gives. No extraction of arbitrary
-- future trace rows is assumed; this uses exactly one actual row.
include P in
theorem carryPivot3506(raw:List Bool)(q b:Nat)(hq:27<q)
 (n T i ip W F x width cut:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A i T)(hWidth:leP A (sc M width) T)(hip:leP A ip (sc M n))
 (hk:ltP A cut width)(hb:¬(M).bit cut x)
 (hNew:(M).bit cut (A.succ x))
 (hLow:∀j,ltP A j cut→¬(M).bit j (A.succ x))
 (hHigh:∀j,ltP A cut j→ltP A j width→((M).bit j (A.succ x)↔(M).bit j x))
 (hFrame:CarryFrame3506 A P (num M q) (num M b) n T i W x width cut ip)
 (hTable:StdCarryZero3506 raw q b):
 (M).bit (stateAtI M (num M q) (num M b) n T (sc M i) (num M 27)) W∧
 (M).bit (inputAtI M (num M q) (num M b) n T (sc M i) ip) W∧
 (M).bit (headAtI M (num M q) (num M b) n T (sc M i) J (sc M (A.succ cut))) W∧
 WitnessTape3434 A P (num M q) (num M b) n T (sc M i) W (A.succ x) width:=by
 obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
 have hHead:leP A (sc M cut) T:=by
   rw [scEq3005 A P] at hWidth ⊢
   exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hk) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hWidth)
 have hm:moveI M (sc M cut) (sc M (A.succ cut)) (num M 2):=Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P cut]⟩)
 have hIM:inputMoveI M ip ip (num M 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 have hRead:=carryZero3506 A P _ _ _ _ _ _ _ _ _ _ hFrame hk hb
 obtain ⟨hs,hin,hh,_,hw,hKeep⟩:=verifyStep3410 A P raw q b 22 a 0 27 1 2 1 (by omega) (by omega)
  n T i ip ip (sc M cut) (sc M (A.succ cut)) W F hTrace hi hHead hip hFrame.1 hFrame.2.1 hSym hFrame.2.2.1 hRead
  (hTable a ha) hm hIM
 have hz:A.zero≠sc M cut:=by
   intro h
   have he:A.zero=A.succ cut:=by simpa only [scEq3005 A P] using h
   have hbad:ltP A cut A.zero:=he.symm ▸ (lt_self_succ A C cut)
   exact lt_irrefl A C _ (lt_le_trans A C _ _ _ hbad (zero_le A C _))
 have hright:sc M width≠sc M cut:=fun he=>((strictPA3085 A P _ _).mpr hk).2 (scInject3506 A P _ _ he).symm
 have hK0:=hKeep A.zero (zero_le A C _) hz
 have hKR:=hKeep (sc M width) hWidth hright
 refine ⟨hs,hin,hh,(pairTransport3245 A P W W _ _ _ hK0.1 hK0.2).mp hFrame.2.2.2.1,
    (pairTransport3245 A P W W _ _ _ hKR.1 hKR.2).mp hFrame.2.2.2.2.1,?_⟩
 intro p hp
 by_cases he:p=cut
 · subst p
   exact ⟨fun _=>hw,fun h=>False.elim (h hNew)⟩
 · have hBound:leP A (sc M p) T:=by
     rw [scEq3005 A P] at hWidth ⊢
     exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hWidth)
   have hKP:=hKeep (sc M p) hBound (fun h=>he (scInject3506 A P _ _ h))
   have hOld:=hFrame.2.2.2.2.2 p hp
   have hB:¬(M).bit (cellAtI M (num M q) (num M b) n T (sc M i) J (sc M p)) W:=fun h=>hOld.1 (hKP.1.mpr h)
   have hEq:((M).bit (sc M (cellAtI M (num M q) (num M b) n T (sc M i) J (sc M p))) W↔(M).bit p (A.succ x)):=by
     rw [←hKP.2,hOld.2]
     rcases (le_total A C p cut) with hl|hr
     · have hlt:ltP A p cut:=(strictPA3085 A P _ _).mp ⟨hl,he⟩
       simp [hlt,hLow p hlt]
     · have hlt:ltP A cut p:=(strictPA3085 A P _ _).mp ⟨hr,Ne.symm he⟩
       have hn:¬ltP A p cut:=fun h=>lt_irrefl A C _ (lt_trans A C _ _ _ hlt h)
       simp [hn,hHigh p hlt hp]
   exact ⟨fun h=>(payloadPair3506 A P W _ true).mpr ⟨hB, by simp [hEq,h]⟩,
          fun h=>(payloadPair3506 A P W _ false).mpr ⟨hB, by simp [hEq,h]⟩⟩

#print axioms carryPivot3506
end ATG.PAResearch.L3506
