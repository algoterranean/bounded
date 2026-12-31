import PaidCap3530
namespace ATG.PAResearch.L3530
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3338 ATG.PAResearch.L3378 ATG.PAResearch.L3346
open ATG.PAResearch.L3402 ATG.PAResearch.L3386
open ATG.PAResearch.L3522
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
theorem capPrefixLeft3530(raw:List Bool)(q b:Nat)(hq:14<q)
 (n T start W F ip total remain L k:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add (sc M start) L) T)(hip:leP A ip (sc M n))(hSize:leP A (sc M total) T)
 (hLen:A.add L remain=total)
 (hTape:CapTape3522 A P (num M q) (num M b) n T start W total remain)
 (hBase:CapEcho3522 A P (num M q) (num M b) n T start start W (num M 8) ip (sc M total))
 (hTable:StdCapConsume3522 raw q b)(hk:leP A k L):
 CapScan3522 A P false k (num M q) (num M b) n T (sc M start) start W (num M 10) ip total:=by
 have hi:ltP A start T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _)
  (le_trans A C _ _ _ (add_ge_left A (sc M start) L) hEnd)
 have hStep:=capEchoStep3522 A P raw q b 8 2 10 0 (by omega) (by omega) n T start start ip (sc M total) total W F
  hTrace hi hSize hip hTape.2.1 hBase hTable.1 (Or.inl ⟨rfl,Or.inr rfl⟩)
 have hRead(k h:A.α)(hk:ltP A k L)(hh:A.add k h=total):
  leP A h T∧pairAtI M W (cellAtI M (num M q) (num M b) n T start J h) (num M 0):=by
   have hhT:leP A h total:=by rw [←hh];exact add_ge_right A C _ _
   have hhB:leP A h T:=le_trans A C _ _ _ hhT (le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hSize)
   have hR:ltP A remain h:=by
    by_contra hn
    have hLE:leP A h remain:=not_lt_le A C _ _ hn
    have hA:leP A (A.add k h) (A.add k remain):=by
     obtain ⟨d,hd⟩:=hLE
     exact ⟨d,by rw [add_assoc A C,hd]⟩
    have hB:ltP A (A.add k remain) (A.add L remain):=by
     rw [add_comm A C k remain,add_comm A C L remain]
     exact add_lt_mono_left A C _ _ remain hk
    have hBad:=le_lt_trans A C _ _ _ hA hB
    rw [hh,hLen] at hBad
    exact lt_irrefl A C total hBad
   exact ⟨hhB,(hTape.2.2 h (le_lt_trans A C _ _ _ (zero_le A C _) hR) hhT).2 hR⟩
 exact capScanAll3522 A P raw q b 10 (by omega) false n T (sc M start) start W F ip total L k
  hTrace hEnd hip hk (fun _=>by rw [←hLen];exact add_ge_left A _ _)
  (fun j h hj hh=>hRead j h hj hh) hStep hTable.2.1

include P in
theorem capPrefixRight3530(raw:List Bool)(q b:Nat)(hq:14<q)
 (n T start W F ip total pred L k:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start L) T)(hip:leP A ip (sc M n))(hSize:leP A (sc M total) T)
 (hLen:A.add L (A.succ pred)=total)
 (hTape:CapTape3522 A P (num M q) (num M b) n T start W total pred)
 (hBase:CapEcho3522 A P (num M q) (num M b) n T start start W (num M 12) ip (sc M (A.succ pred)))
 (hTable:StdCapConsume3522 raw q b)(hk:leP A k L):
 CapScan3522 A P true k (num M q) (num M b) n T start start W (num M 12) ip (sc M (A.succ pred)):=by
 have hSum:A.add (sc M (A.succ pred)) L=sc M total:=by
  rw [add_comm A C (sc M (A.succ pred)) L,scEq3005 A P (A.succ pred),scEq3005 A P total,(C).addS,hLen]
 have hRead(k h:A.α)(hk:ltP A k L)(he:h=A.add (sc M (A.succ pred)) k):
  leP A h T∧pairAtI M W (cellAtI M (num M q) (num M b) n T start J h) (num M 0):=by
  have hlt:ltP A h (sc M total):=by rw [he,←hSum];exact add_lt_mono_left A C _ _ (sc M (A.succ pred)) hk
  have hle:leP A h total:=by rw [scEq3005 A P] at hlt;exact (lt_succ_le A C _ _).mp hlt
  have hp:ltP A pred h:=by
   have h0:ltP A pred (sc M (A.succ pred)):=by
    rw [scEq3005 A P];exact lt_trans A C _ _ _ (lt_self_succ A C _) (lt_self_succ A C _)
   exact lt_le_trans A C _ _ _ h0 (by rw [he];exact add_ge_left A (sc M (A.succ pred)) k)
  exact ⟨le_trans A C _ _ _ (lt_le A _ _ hlt) hSize,(hTape.2.2 h (le_lt_trans A C _ _ _ (zero_le A C _) hp) hle).2 hp⟩
 exact capScanAll3522 A P raw q b 12 (by omega) true n T start start W F ip (sc M (A.succ pred)) L k
  hTrace hEnd hip hk (fun h=>by cases h)
  (fun j h hj hh=>hRead j h hj hh) hBase hTable.2.2.2.1

#print axioms capPrefixLeft3530
#print axioms capPrefixRight3530
end ATG.PAResearch.L3530
