import Overflow3506
import GrowCandidate3426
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

local notation "K" => num M 3

-- Actual growth at an arbitrary width. The physical next cell is
-- initially blank; this explicit condition is not part of the
-- historical logical WitnessTape predicate.
include P in
theorem growWidth3506(raw:List Bool)(q b:Nat)(hq:35<q)
 (n T i ip W F x width:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A (sc M i) T)(hip:leP A ip (sc M n))(hWidth:leP A (sc M (A.succ width)) T)
 (hAdvance:GrowWidth3498 A P x width n)
 (hSt:(M).bit (stateAtI M (num M q) (num M b) n T i (num M 28)) W)
 (hIn:(M).bit (inputAtI M (num M q) (num M b) n T i ip) W)
 (hHead:(M).bit (headAtI M (num M q) (num M b) n T i J (sc M width)) W)
 (hWidthHead:(M).bit (headAtI M (num M q) (num M b) n T i K (sc M width)) W)
 (hMeasure:Measured3394 A P (num M q) (num M b) n T i n W)
 (hLeft:pairAtI M W (cellAtI M (num M q) (num M b) n T i J A.zero) (num M 2))
 (hRight:pairAtI M W (cellAtI M (num M q) (num M b) n T i J (sc M width)) (num M 2))
 (hBlank:pairAtI M W (cellAtI M (num M q) (num M b) n T i J (sc M (A.succ width))) (num M 0))
 (hZeros:∀p,ltP A p width→pairAtI M W (cellAtI M (num M q) (num M b) n T i J (sc M p)) (num M 0))
 (hTable:StdGrow3426 raw q b):
 (M).bit (stateAtI M (num M q) (num M b) n T (sc M (sc M i)) (num M 8)) W∧
 (M).bit (inputAtI M (num M q) (num M b) n T (sc M (sc M i)) ip) W∧
 (M).bit (headAtI M (num M q) (num M b) n T (sc M (sc M i)) J (sc M (A.succ width))) W∧
 WitnessTape3434 A P (num M q) (num M b) n T (sc M (sc M i)) W (A.succ x) (A.succ width):=by
 have hi0:ltP A i T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _) (lt_le A _ _ hi)
 have ho:leP A (sc M width) T:=le_trans A C _ _ _ (by simp only [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hWidth
 obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
 have hIM:inputMoveI M ip ip (num M 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 have hm1:moveI M (sc M width) (sc M (A.succ width)) (num M 2):=Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P width]⟩)
 have hm2:moveI M (sc M (A.succ width)) (sc M (A.succ width)) (num M 1):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 have hWR:pairAtI M W (cellAtI M (num M q) (num M b) n T i K (sc M width)) (num M 1):=by
  have hh:=hMeasure.1 width hAdvance.1
  rw [scEq3005 A P]
  exact Or.inr (Or.inl ⟨(oneNum3370 A P).symm,hh.1,hh.2⟩)
 obtain ⟨hs1,hin1,hh1,_,hw1,hKeep1⟩:=widthStep3426 A P raw q b 28 a 2 1 35 0 2 1 (by omega) (by omega)
  n T i ip ip (sc M width) (sc M (A.succ width)) (sc M width) W F hTrace hi0 ho hip hSt hIn hSym hHead hRight ho hWidthHead hWR (hTable.1 a ha) hm1 hIM
 have hNe:sc M (A.succ width)≠sc M width:=fun h=>((strictPA3085 A P _ _).mpr (lt_self_succ A C width)).2 (scInject3506 A P _ _ h).symm
 have hK:=hKeep1 _ hWidth hNe
 have hBlank':pairAtI M W (cellAtI M (num M q) (num M b) n T (sc M i) J (sc M (A.succ width))) (num M 0):=
  (pairTransport3245 A P W W _ _ _ hK.1 hK.2).mp hBlank
 obtain ⟨hs2,hin2,hh2,_,hw2,hKeep2⟩:=verifyStep3410 A P raw q b 35 a 0 8 2 1 1 (by omega) (by omega)
  n T (sc M i) ip ip (sc M (A.succ width)) (sc M (A.succ width)) W F hTrace hi hWidth hip hs1 hin1 hSym hh1 hBlank' (hTable.2 a ha) hm2 hIM
 have hNoZero(p:A.α):A.zero≠sc M p:=by
  intro he
  have hh:ltP A p A.zero:=by
   have he':A.zero=A.succ p:=by simpa only [scEq3005 A P] using he
   exact he'.symm ▸ lt_self_succ A C p
  exact lt_irrefl A C _ (lt_le_trans A C _ _ _ hh (zero_le A C _))
 have hLeft1:=hKeep1 _ (zero_le A C _) (hNoZero width)
 have hLeft2:=hKeep2 _ (zero_le A C _) (hNoZero (A.succ width))
 refine ⟨hs2,hin2,hh2,(pairTransport3245 A P W W _ _ _ hLeft2.1 hLeft2.2).mp ((pairTransport3245 A P W W _ _ _ hLeft1.1 hLeft1.2).mp hLeft),hw2,?_⟩
 intro p hp
 have hZ:¬(M).bit p (A.succ x):=hAdvance.2.2.2.2 p hp
 refine ⟨fun h=>False.elim (hZ h),fun _=>?_⟩
 have hP:leP A p width:=(lt_succ_le A C _ _).mp hp
 rcases (le_lt_or_eq A C _ _).mp hP with hl|he
 · have hBound:leP A (sc M p) T:=by
     rw [scEq3005 A P] at ho ⊢
     exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hl) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) ho)
   have hN1:sc M p≠sc M width:=fun h=>((strictPA3085 A P _ _).mpr hl).2 (scInject3506 A P _ _ h)
   have hN2:sc M p≠sc M (A.succ width):=fun h=>((strictPA3085 A P _ _).mpr hp).2 (scInject3506 A P _ _ h)
   have hK1:=hKeep1 _ hBound hN1
   have hK2:=hKeep2 _ hBound hN2
   exact (pairTransport3245 A P W W _ _ _ hK2.1 hK2.2).mp ((pairTransport3245 A P W W _ _ _ hK1.1 hK1.2).mp (hZeros p hl))
 · subst p
   have hK2:=hKeep2 _ ho (Ne.symm hNe)
   exact (pairTransport3245 A P W W _ _ _ hK2.1 hK2.2).mp hw1

#print axioms growWidth3506
end ATG.PAResearch.L3506
