import DestExit3556
namespace ATG.PAResearch.D3556
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.D3548 ATG.PAResearch.L3346 ATG.PAResearch.L3245 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L3338 ATG.PAResearch.L3330
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
include P in
theorem actualShortBlockFrame3556(q b n T e W F i S D r m d oldS:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:EndBlockTable3556 A P q b e W S D false parity)
 (hq:ltP A S q)(hi:ltP A i T)(hr:ltP A r m)(hm:leP A (A.succ m) T)
 (hd:leP A (A.succ d) T)(hoS:leP A oldS T)
 (hs:(M).bit (stateAtI M q b n T i S) W)
 (hhB:(M).bit (headAtI M q b n T i (num M 1) (A.succ r)) W)
 (hBase:∀p,ltP A p m→ oneBits3346 A P W (cellAtI M q b n T i (num M 1) (A.succ p)))
 (hBleft:twoBits3346 A P W (cellAtI M q b n T i (num M 1) A.zero))
 (hBright:twoBits3346 A P W (cellAtI M q b n T i (num M 1) (A.succ m)))
 (hhD:(M).bit (headAtI M q b n T i (dstLane3556 A P parity) (A.succ d)) W)
 (hDdata:∀p,ltP A p d→ oneBits3346 A P W (cellAtI M q b n T i (dstLane3556 A P parity) (A.succ p)))
 (hDleft:twoBits3346 A P W (cellAtI M q b n T i (dstLane3556 A P parity) A.zero))
 (hhS:(M).bit (headAtI M q b n T i (srcLane3540 A P parity) oldS) W)
 (hcS:pairAtI M W (cellAtI M q b n T i (srcLane3540 A P parity) oldS) (num M 2)):
 BackCore3548 A P A.zero r q b n T (sc M i) W D m∧
 DestBackCore3556 A P A.zero d q b n T (sc M i) W D d parity:=by
 have hmT:leP A m T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hm
 have hrT:leP A (A.succ r) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hr) hmT
 obtain ⟨hst,hb,hkeepB,hd',hwrite,hkeepD⟩:=actualBlockEnd3556 A P q b n T e W F i S D r d oldS false parity
   hTrace hTable hq hi hrT hd hoS hs hhB ((onePair3540 A P _ _).mpr (hBase r hr)) hhD hhS (fun _=>hcS)
 constructor
 · unfold BackCore3548
   rw [(C).add0]
   refine ⟨hst,⟨r,(C).add0 r,hb⟩,?_,?_,?_⟩
   · intro p hp
     have hpt:leP A (A.succ p) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp) hmT
     obtain ⟨h0,h1⟩:=hkeepB _ hpt
     exact ⟨fun h=>(hBase p hp).1 (h0.mpr h),h1.mp (hBase p hp).2⟩
   · obtain ⟨h0,h1⟩:=hkeepB A.zero (zero_le A C _)
     exact ⟨h0.mp hBleft.1,fun hb=>hBleft.2 (h1.mpr hb)⟩
   · obtain ⟨h0,h1⟩:=hkeepB _ hm
     exact ⟨h0.mp hBright.1,fun hb=>hBright.2 (h1.mpr hb)⟩
 · unfold DestBackCore3556
   rw [(C).add0]
   refine ⟨hst,⟨d,(C).add0 d,hd'⟩,?_,?_,?_⟩
   · intro p hp
     have hp':leP A (A.succ p) d:=(succ_le_lt A C _ _).mpr hp
     have hdt:leP A d T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hd
     have hne:A.succ p≠A.succ d:=by
       intro he;exact lt_not_le A C _ _ (lt_self_succ A C d) (he ▸ hp')
     obtain ⟨h0,h1⟩:=hkeepD _ (le_trans A C _ _ _ hp' hdt) hne
     exact ⟨fun h=>(hDdata p hp).1 (h0.mpr h),h1.mp (hDdata p hp).2⟩
   · obtain ⟨h0,h1⟩:=hkeepD A.zero (zero_le A C _) (fun he=>(C).noZero d he.symm)
     exact ⟨h0.mp hDleft.1,fun hb=>hDleft.2 (h1.mpr hb)⟩
   · rcases hwrite with ⟨he,_,_⟩|⟨he,_,_⟩|⟨_,h0,h1⟩
     · exact False.elim ((digitSeparation3269 A P).2.1 he.symm)
     · exact False.elim ((digitSeparation3269 A P).2.2 he.symm)
     · exact ⟨h0,h1⟩
#print axioms actualShortBlockFrame3556
end ATG.PAResearch.D3556
