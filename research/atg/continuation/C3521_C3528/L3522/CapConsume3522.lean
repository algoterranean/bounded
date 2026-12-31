import CapScan3522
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

-- Current physical cap tape: paid cells are 1 up to remaining,
-- consumed cells are 0 thereafter; both sentinels are 2.
def CapTape3522(q b n T row W total remain:A.α):Prop:=
 pairAtI M W (cellAtI M q b n T row J A.zero) (num M 2)∧
 pairAtI M W (cellAtI M q b n T row J (sc M total)) (num M 2)∧
 ∀p,ltP A A.zero p→leP A p total→
  (leP A p remain→pairAtI M W (cellAtI M q b n T row J p) (num M 1))∧
  (ltP A remain p→pairAtI M W (cellAtI M q b n T row J p) (num M 0))

def StdCapConsume3522(raw:List Bool)(q b:Nat):Prop:=
 StdCapRow3402 raw q b 8 2 10 2 0∧
 StdCapRow3402 raw q b 10 0 10 0 0∧
 StdCapRow3402 raw q b 10 1 12 0 2∧
 StdCapRow3402 raw q b 12 0 12 0 2∧
 StdCapRow3402 raw q b 12 2 14 2 1

-- Actual cap consumption left scan. The remaining count can be
-- nonstandard. Exactly L+1 rows (L=already consumed count).
include P in
theorem capSeek3522(raw:List Bool)(q b:Nat)(hq:14<q)
 (n T start W F ip total remain L:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add (sc M start) L) T)(hip:leP A ip (sc M n))(hSize:leP A (sc M total) T)
 (hLen:A.add L remain=total)
 (hTape:CapTape3522 A P (num M q) (num M b) n T start W total remain)
 (hBase:CapEcho3522 A P (num M q) (num M b) n T start start W (num M 8) ip (sc M total))
 (hTable:StdCapConsume3522 raw q b):
 CapEcho3522 A P (num M q) (num M b) n T start (A.add (sc M start) L) W (num M 10) ip remain:=by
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
 obtain ⟨h,he,hFrame⟩:=capScanAll3522 A P raw q b 10 (by omega) false n T (sc M start) start W F ip total L L
  hTrace hEnd hip (le_refl A C _) (fun _=>by rw [←hLen];exact add_ge_left A _ _)
  (fun k h hk hh=>hRead k h hk hh) hStep hTable.2.1
 have hEq:h=remain:=add_cancel_left A C _ _ L (he.trans hLen.symm)
 simpa only [hEq] using hFrame

#print axioms capSeek3522
end ATG.PAResearch.L3522
