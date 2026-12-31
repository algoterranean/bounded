import InputRewind3522
namespace ATG.PAResearch.L3522
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3402
open ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

def StdSealAny3522(raw:List Bool)(q b:Nat):Prop:=
 (∀a:Nat,a≤3→StdVerifyRow3410 raw q b 14 a 2 16 2 0 1)∧
 StdRew3434 raw q b 16 18

-- Arbitrary marked candidate at actual seal state14. No empty-word
-- restriction, no supplied intermediate frames. Candidate tape fully
-- preserved and actual read-only input stays at its previous address.
include P in
theorem sealAny3522(raw:List Bool)(q b:Nat)(hq:20<q)
 (n T i origin ip W F w width:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add (sc M i) width) T)(hWidth:leP A (sc M width) T)(hip:leP A ip (sc M n))
 (hTape:WitnessTape3434 A P (num M q) (num M b) n T origin W w width)
 (hBase:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M 14) ip (sc M width))
 (hTable:StdSealAny3522 raw q b):
 EchoFrame3426 A P (num M q) (num M b) n T origin (sc M (A.add (sc M i) width)) W (num M 18) ip A.zero:=by
 have hi:ltP A i T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _)
  (le_trans A C _ _ _ (add_ge_left A (sc M i) width) (lt_le A _ _ hEnd))
 have hLen:leP A width T:=le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hWidth
 obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
 have hNext:=echoStep3426 A P raw q b 14 a 2 16 0 1 (by omega) (by omega)
  n T origin i ip ip (sc M width) width W F hTrace hi hWidth hip hSym hTape.2.1 hBase (hTable.1 a ha)
  (Or.inl ⟨rfl,Or.inr rfl⟩) (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩))
 have hPayload:∀p,ltP A p width→∃tr:Nat,tr≤1∧pairAtI M W (cellAtI M (num M q) (num M b) n T origin J (sc M p)) (num M tr):=by
  intro p hp
  obtain ⟨tr,htr,hr,_⟩:=witnessRead3434 A P _ _ _ _ _ _ _ _ p hTape hp
  exact ⟨tr,htr,hr⟩
 exact rewindExit3434 A P raw q b 16 18 (by omega) (by omega) width n T (sc M i) origin W F ip
  hTrace hTable.2 hEnd hLen hip hPayload hTape.1 hNext

-- Compose arbitrary input rewind with preservation of every physical
-- candidate cell. The input head may be at any represented address.
include P in
theorem rewindEcho3522(raw:List Bool)(q b:Nat)(hq:20<q)
 (n T origin start W F ip:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hTable:StdInputRewind3410 raw q b)(hEcho:StdCandidateWidth3402 raw q b 18)
 (hip:leP A ip (sc M n))(hEnd:ltP A (A.add start ip) T)
 (hLeft:pairAtI M W (cellAtI M (num M q) (num M b) n T origin J A.zero) (num M 2))
 (hBase:EchoFrame3426 A P (num M q) (num M b) n T origin start W (num M 18) ip A.zero):
 EchoFrame3426 A P (num M q) (num M b) n T origin (sc M (A.add start ip)) W (num M 20) (M).one A.zero:=by
 let q':=num M q;let b':=num M b
 let len:=A.succ ip
 let row:=A.succ (A.add start ip)
 have hRBase:RewindCore3522 A P A.zero n q' b' T start W ip:=by
  refine ⟨ip,zero_add A C _,?_⟩
  rw [(C).add0]
  obtain ⟨hs,hin,hh,hCells⟩:=hBase
  have hc:=hCells A.zero (zero_le A C _)
  exact ⟨hs,hin,hh,pairTwoBits3410 A P _ _ ((pairTransport3245 A P W W _ _ _ hc.1 hc.2).mp hLeft)⟩
 have hS(k:A.α)(hk:ltP A k len):
  ∃p,leP A p (sc M n)∧(M).bit (stateAtI M q' b' n T (A.add start k) (num M 18)) W∧
   (M).bit (inputAtI M q' b' n T (A.add start k) p) W∧(18=4→p≠sc M n):=by
  obtain ⟨p,hold,hst,hin,_,_⟩:=rewindAllAt3522 A P raw q b hq n T start W F k ip hTrace hTable hip
    (lt_le A _ _ hEnd) ((lt_succ_le A C _ _).mp hk) hRBase
  have hIp:leP A p (sc M n):=le_trans A C _ _ _ (by rw [←hold];exact add_ge_right A C _ _) hip
  exact ⟨p,hIp,hst,hin,by omega⟩
 have hLen:A.add start len=row:=(C).addS _ _
 have hStable:=stableCandidateSegment3402 A P raw q b 18 (by omega) (by decide) len n T start W F A.zero
  hTrace hEcho (by rw [hLen];exact (succ_le_lt A C _ _).mpr hEnd) (zero_le A C _) hS hBase.2.2.1
 rw [hLen] at hStable
 obtain ⟨hs,hin,hh,_⟩:=rewindExit3522 A P raw q b hq n T start W F ip hTrace hTable hip hEnd hRBase
 refine ⟨?_,?_,?_,?_⟩
 · rw [scEq3005 A P];exact hs
 · rw [scEq3005 A P];exact hin
 · rw [scEq3005 A P];exact hh
 · rw [scEq3005 A P];intro p hp
   exact ⟨(hBase.2.2.2 p hp).1.trans (hStable.2 p hp).1,(hBase.2.2.2 p hp).2.trans (hStable.2 p hp).2⟩

#print axioms sealAny3522
#print axioms rewindEcho3522
end ATG.PAResearch.L3522
