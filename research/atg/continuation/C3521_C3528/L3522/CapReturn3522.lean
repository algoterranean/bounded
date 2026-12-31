import CapPaid3522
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

-- From actual state12 after consuming the selected slot, rewind right
-- through exactly the already-spent suffix, then exit at seal14.
include P in
theorem capReturn3522(raw:List Bool)(q b:Nat)(hq:14<q)
 (n T start W F ip total pred L:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add start L) T)(hip:leP A ip (sc M n))(hSize:leP A (sc M total) T)
 (hLen:A.add L (A.succ pred)=total)
 (hTape:CapTape3522 A P (num M q) (num M b) n T start W total pred)
 (hBase:CapEcho3522 A P (num M q) (num M b) n T start start W (num M 12) ip (sc M (A.succ pred)))
 (hTable:StdCapConsume3522 raw q b):
 CapEcho3522 A P (num M q) (num M b) n T start (sc M (A.add start L)) W (num M 14) ip (sc M total)∧
 CapTape3522 A P (num M q) (num M b) n T (sc M (A.add start L)) W total pred:=by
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
 obtain ⟨h,he,hFrame⟩:=capScanAll3522 A P raw q b 12 (by omega) true n T start start W F ip (sc M (A.succ pred)) L L
  hTrace (lt_le A _ _ hEnd) hip (le_refl A C _) (fun h=>by cases h)
  (fun k h hk hh=>hRead k h hk hh) hBase hTable.2.2.2.1
 have hEq:h=sc M total:=he.trans hSum
 have hFrame':CapEcho3522 A P (num M q) (num M b) n T start (A.add start L) W (num M 12) ip (sc M total):=hEq ▸ hFrame
 have hFinal:=capEchoStep3522 A P raw q b 12 2 14 1 (by omega) (by omega) n T start (A.add start L) ip
  (sc M total) (sc M total) W F hTrace hEnd hSize hip hTape.2.1 hFrame' hTable.2.2.2.2
  (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩))
 exact ⟨hFinal,capTapeTransport3522 A P _ _ _ _ _ _ _ _ _ _ _ _ hSize hTape hFinal⟩

#print axioms capReturn3522
end ATG.PAResearch.L3522
