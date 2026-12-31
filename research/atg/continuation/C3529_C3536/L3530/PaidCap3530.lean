import CapReturn3522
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

def seekRow3530(start L:A.α):A.α:=A.add (A.succ start) L
def pivotRow3530(start L:A.α):A.α:=A.succ (seekRow3530 A start L)
def paidRow3530(start L:A.α):A.α:=A.succ (A.add (pivotRow3530 A start L) L)
def paidElapsed3530(L:A.α):A.α:=A.succ (A.succ (A.succ (A.add L L)))

include P in
theorem paidRowExact3530(start L:A.α):
 paidRow3530 A start L=A.add start (paidElapsed3530 A L):=by
 unfold paidRow3530 pivotRow3530 seekRow3530 paidElapsed3530
 rw [succ_add A C,succ_add A C,succ_add A C,add_assoc A C]
 rw [(C).addS,(C).addS,(C).addS]

-- Actual paid count decremented: complete composition of the three
-- independently verified cap phases, exact same physical history.
include P in
theorem paidCap3530(raw:List Bool)(q b:Nat)(hq:14<q)
 (n T start W F ip total pred L:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add (pivotRow3530 A start L) L) T)(hip:leP A ip (sc M n))(hSize:leP A (sc M total) T)
 (hLen:A.add L (A.succ pred)=total)
 (hTape:CapTape3522 A P (num M q) (num M b) n T start W total (A.succ pred))
 (hBase:CapEcho3522 A P (num M q) (num M b) n T start start W (num M 8) ip (sc M total))
 (hTable:StdCapConsume3522 raw q b):
 CapEcho3522 A P (num M q) (num M b) n T start (seekRow3530 A start L) W (num M 10) ip (A.succ pred)∧
 CapTape3522 A P (num M q) (num M b) n T (seekRow3530 A start L) W total (A.succ pred)∧
 CapEcho3522 A P (num M q) (num M b) n T (pivotRow3530 A start L) (pivotRow3530 A start L) W (num M 12) ip (sc M (A.succ pred))∧
 CapTape3522 A P (num M q) (num M b) n T (pivotRow3530 A start L) W total pred∧
 CapEcho3522 A P (num M q) (num M b) n T (pivotRow3530 A start L) (paidRow3530 A start L) W (num M 14) ip (sc M total)∧
 CapTape3522 A P (num M q) (num M b) n T (paidRow3530 A start L) W total pred:=by
 have hSeek:ltP A (seekRow3530 A start L) T:=lt_le_trans A C _ _ _
  (lt_self_succ A C _) (le_trans A C _ _ _ (add_ge_left A (pivotRow3530 A start L) L) (lt_le A _ _ hEnd))
 have hS:=capSeek3522 A P raw q b hq n T start W F ip total (A.succ pred) L hTrace
  (by simpa only [scEq3005 A P,seekRow3530] using lt_le A _ _ hSeek) hip hSize hLen hTape hBase hTable
 have hSeek':CapEcho3522 A P (num M q) (num M b) n T start (seekRow3530 A start L) W (num M 10) ip (A.succ pred):=by
  simpa only [scEq3005 A P,seekRow3530] using hS
 have hTape':=capTapeTransport3522 A P _ _ _ _ _ _ _ _ _ _ _ _ hSize hTape hSeek'
 have hRemain:leP A (A.succ pred) total:=by rw [←hLen];exact add_ge_right A C _ _
 have hBase':CapEcho3522 A P (num M q) (num M b) n T (seekRow3530 A start L) (seekRow3530 A start L) W (num M 10) ip (A.succ pred):=
  ⟨hSeek'.1,hSeek'.2.1,hSeek'.2.2.1,fun _ _=>⟨Iff.rfl,Iff.rfl⟩⟩
 obtain ⟨hs,hin,hh,hT⟩:=capPivot3522 A P raw q b hq n T (seekRow3530 A start L) W F ip total pred hTrace
   hSeek hip hSize hRemain hTape' hBase' hTable
 have hP:CapEcho3522 A P (num M q) (num M b) n T (pivotRow3530 A start L) (pivotRow3530 A start L) W (num M 12) ip (sc M (A.succ pred)):=by
  simp only [pivotRow3530,←scEq3005 A P (seekRow3530 A start L)]
  exact ⟨hs,hin,hh,fun _ _=>⟨Iff.rfl,Iff.rfl⟩⟩
 have hT':CapTape3522 A P (num M q) (num M b) n T (pivotRow3530 A start L) W total pred:=by
  simpa only [pivotRow3530,scEq3005 A P] using hT
 obtain ⟨hR,hRT⟩:=capReturn3522 A P raw q b hq n T (pivotRow3530 A start L) W F ip total pred L hTrace
  hEnd hip hSize hLen hT' hP hTable
 exact ⟨hSeek',hTape',hP,hT',by simpa only [paidRow3530,scEq3005 A P] using hR,by simpa only [paidRow3530,scEq3005 A P] using hRT⟩

-- Spent-cap branch is not global NO. Actual state10 reads origin
-- sentinel when remaining=0 and goes to integrated status state5.
include P in
theorem spentCap3530(raw:List Bool)(q b:Nat)(hq:14<q)
 (n T start W F ip total:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (seekRow3530 A start total) T)(hip:leP A ip (sc M n))(hSize:leP A (sc M total) T)
 (hTape:CapTape3522 A P (num M q) (num M b) n T start W total A.zero)
 (hBase:CapEcho3522 A P (num M q) (num M b) n T start start W (num M 8) ip (sc M total))
 (hTable:StdCapConsume3522 raw q b)(hSpent:StdCapRow3402 raw q b 10 2 5 2 1):
 CapEcho3522 A P (num M q) (num M b) n T start (A.succ (seekRow3530 A start total)) W (num M 5) ip A.zero∧
 CapTape3522 A P (num M q) (num M b) n T (A.succ (seekRow3530 A start total)) W total A.zero:=by
 have hS:=capSeek3522 A P raw q b hq n T start W F ip total A.zero total hTrace
  (by simpa only [seekRow3530,scEq3005 A P] using lt_le A _ _ hEnd) hip hSize ((C).add0 _) hTape hBase hTable
 have hS':CapEcho3522 A P (num M q) (num M b) n T start (seekRow3530 A start total) W (num M 10) ip A.zero:=by
  simpa only [seekRow3530,scEq3005 A P] using hS
 have hFinal:=capEchoStep3522 A P raw q b 10 2 5 1 (by omega) (by omega) n T start (seekRow3530 A start total)
  ip A.zero A.zero W F hTrace hEnd (zero_le A C _) hip hTape.1 hS' hSpent
  (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩))
 have hT:=capTapeTransport3522 A P _ _ _ _ _ _ _ _ _ _ _ _ hSize hTape hFinal
 simpa only [scEq3005 A P] using And.intro hFinal hT

#print axioms paidRowExact3530
#print axioms paidCap3530
#print axioms spentCap3530
end ATG.PAResearch.L3530
