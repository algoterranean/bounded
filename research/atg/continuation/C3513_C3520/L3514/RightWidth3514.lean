import WidthSegment3514
import RightAll3506
namespace ATG.PAResearch.L3514
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3346
open ATG.PAResearch.L3402 ATG.PAResearch.L3386 ATG.PAResearch.L3394 ATG.PAResearch.L3506 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3245 ATG.PAResearch.L3410 ATG.PAResearch.L3434
open ATG.PAResearch.L3426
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

include P in
theorem rightWidth3514(raw:List Bool)(q b:Nat)(hq:27<q)
 (n T start ip W F x width h L wh:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start L) T)(hWidth:leP A (sc M width) T)(hip:leP A ip (sc M n))
 (hLen:A.add h L=sc M width)(hPos:ltP A A.zero h)(hWH:leP A wh T)
 (hTape:WitnessTape3434 A P (num M q) (num M b) n T start W x width)
 (hBase:EchoFrame3426 A P (num M q) (num M b) n T start start W (num M 27) ip h)
 (hHead:(M).bit (headAtI M (num M q) (num M b) n T start J wh) W)
 (hTable:StdRight3506 raw q b)(hEcho:∀tr:Nat,tr≤1→StdWidthEcho3514 raw q b 27 tr):
 WidthStable3514 A P (num M q) (num M b) n T start (A.add start L) W wh:=by
 -- Use literal forward frame induction, which also supports prefixes that
 -- end before the marker. Its local proof is repeated only to expose the
 -- actual intermediate states for the width quiet segment.
 let ρ:=rightEnv3506 A L (num M q) (num M b) n T start start W ip h
 have h0:feval E (Arithmetic.push A.zero ρ) rightD3506:=
  (rightExact3506 A P _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>by rw [(C).add0,(C).add0];exact hBase)
 have hs(k:A.α)(hPrev:feval E (Arithmetic.push k ρ) rightD3506):
  feval E (Arithmetic.push (A.succ k) ρ) rightD3506:=by
   apply (rightExact3506 A P _ _ _ _ _ _ _ _ _ _ _).mpr
   intro hk
   have hlt:ltP A k L:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have hltHead:ltP A (A.add h k) (sc M width):=hLen ▸ (add_lt_mono_left A C _ _ h hlt)
   have hHeadB:leP A (A.add h k) T:=le_trans A C _ _ _ (lt_le A _ _ hltHead) hWidth
   have hHeadPos:ltP A A.zero (A.add h k):=lt_le_trans A C _ _ _ hPos (add_ge_left A h k)
   obtain he|⟨p,hp⟩:=zero_or_succ A C (A.add h k)
   · exact False.elim (lt_irrefl A C _ (he ▸ hHeadPos))
   have hp':A.add h k=sc M p:=by simpa only [scEq3005 A P] using hp
   have hP:ltP A p width:=by
     have h:=hltHead
     simp only [hp',scEq3005 A P] at h
     exact (succ_le_lt A C _ _).mp ((lt_succ_le A C _ _).mp h)
   obtain ⟨tr,htr,hRead,_⟩:=witnessRead3434 A P _ _ _ _ _ _ _ _ p hTape hP
   obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
   have hRead':pairAtI M W (cellAtI M (num M q) (num M b) n T start K (A.add h k)) (num M tr):=hp'.symm ▸ hRead
   have hm:moveI M (A.add h k) (A.add h (A.succ k)) (num M 2):=
     Or.inr (Or.inr ⟨rfl,by rw [shiftedSucc2989 A P]⟩)
   have hIM:inputMoveI M ip ip (num M 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
   have hNext:=echoStep3426 A P raw q b 27 a tr 27 2 1 hq (by omega)
     n T start (A.add start k) ip ip (A.add h k) (A.add h (A.succ k)) W F hTrace hi hHeadB hip hSym hRead'
     ((rightExact3506 A P _ _ _ _ _ _ _ _ _ _ _).mp hPrev (lt_le A _ _ hlt))
     (hTable.1 a tr ha htr) hm hIM
   simpa only [shiftedSucc2989 A P] using hNext
 apply widthSegment3514 A P raw q b n T start L W F wh hTrace hEnd hWH _ hHead
 intro k hk
 have hF:EchoFrame3426 A P (num M q) (num M b) n T start (A.add start k) W (num M 27) ip (A.add h k):=
  (rightExact3506 A P _ _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C rightD3506 ρ h0 hs k) (lt_le A _ _ hk)
 have hltHead:ltP A (A.add h k) (sc M width):=hLen ▸ (add_lt_mono_left A C _ _ h hk)
 have hHeadB:leP A (A.add h k) T:=le_trans A C _ _ _ (lt_le A _ _ hltHead) hWidth
 have hHeadPos:ltP A A.zero (A.add h k):=lt_le_trans A C _ _ _ hPos (add_ge_left A h k)
 obtain he|⟨p,hp⟩:=zero_or_succ A C (A.add h k)
 · exact False.elim (lt_irrefl A C _ (he ▸ hHeadPos))
 have hp':A.add h k=sc M p:=by simpa only [scEq3005 A P] using hp
 have hP:ltP A p width:=by
   have h:=hltHead
   simp only [hp',scEq3005 A P] at h
   exact (succ_le_lt A C _ _).mp ((lt_succ_le A C _ _).mp h)
 obtain ⟨tr,htr,hRead,_⟩:=witnessRead3434 A P _ _ _ _ _ _ _ _ p hTape hP
 have hRead':pairAtI M W (cellAtI M (num M q) (num M b) n T start K (A.add h k)) (num M tr):=hp'.symm ▸ hRead
 have hEq:=hF.2.2.2 (A.add h k) hHeadB
 exact ⟨27,tr,hq,hEcho tr htr,hF.1,A.add h k,hHeadB,hF.2.2.1,(pairTransport3245 A P W W _ _ _ hEq.1 hEq.2).mp hRead'⟩

#print axioms rightWidth3514
end ATG.PAResearch.L3514
