import CapScanSyntax3522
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
theorem capEchoStep3522(raw:List Bool)(q b s tr dst mv:Nat)(hs:s<q)(hd:dst≤q+1)
 (n T origin i ip h h' W F:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A i T)(ho:leP A h T)(hip:leP A ip (sc M n))
 (hOrig:pairAtI M W (cellAtI M (num M q) (num M b) n T origin J h) (num M tr))
 (hFrame:CapEcho3522 A P (num M q) (num M b) n T origin i W (num M s) ip h)
 (hTable:StdCapRow3402 raw q b s tr dst tr mv)(hMove:moveI M h h' (num M mv)):
 CapEcho3522 A P (num M q) (num M b) n T origin (sc M i) W (num M dst) ip h':=by
 have hh:=hFrame.2.2.2 h ho
 have hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i J h) (num M tr):=
  (pairTransport3245 A P W W _ _ _ hh.1 hh.2).mp hOrig
 obtain ⟨hs',hin,hh',_,hw,hKeep⟩:=capStep3522 A P raw q b s tr dst tr mv hs hd
  n T i h h' ip W F hTrace hi ho hip hFrame.1 hFrame.2.1 hFrame.2.2.1 hRead hTable hMove
 refine ⟨hs',hin,hh',fun p hp=>?_⟩
 by_cases he:p=h
 · subst p;exact pairBits3269 A P W W _ _ (num M tr) hOrig hw
 · exact ⟨(hFrame.2.2.2 p hp).1.trans (hKeep p hp he).1,(hFrame.2.2.2 p hp).2.trans (hKeep p hp he).2⟩

-- A literal internal left/right scan of zeros on the actual cap
-- tape. Initial and final head arithmetic is exact, all cells echoed.
include P in
theorem capScanAll3522(raw:List Bool)(q b s:Nat)(hs:s<q)(right:Bool)
 (n T start origin W F ip h0 L k0:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start L) T)(hip:leP A ip (sc M n))(hk0:leP A k0 L)
 (hLower:right=false→leP A L h0)
 (hRead:∀k h,ltP A k L→(if right then h=A.add h0 k else A.add k h=h0)→
    leP A h T∧pairAtI M W (cellAtI M (num M q) (num M b) n T origin J h) (num M 0))
 (hBase:CapEcho3522 A P (num M q) (num M b) n T origin start W (num M s) ip h0)
 (hTable:StdCapRow3402 raw q b s 0 s 0 (if right then 2 else 0)):
 CapScan3522 A P right k0 (num M q) (num M b) n T start origin W (num M s) ip h0:=by
 let ρ:=capEnv3522 A L (num M q) (num M b) n T start origin W (num M s) ip h0
 have h0':CapScan3522 A P right A.zero (num M q) (num M b) n T start origin W (num M s) ip h0:=by
  refine ⟨h0,?_,?_⟩
  · cases right <;> simp [(C).add0,zero_add A C]
  · rw [(C).add0];exact hBase
 have hb:feval E (Arithmetic.push A.zero ρ) (capScanD3522 right):=
  (capScanExact3522 A P right _ _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>h0')
 have hstep(k:A.α)(hPrev:feval E (Arithmetic.push k ρ) (capScanD3522 right)):
  feval E (Arithmetic.push (A.succ k) ρ) (capScanD3522 right):=by
   apply (capScanExact3522 A P right _ _ _ _ _ _ _ _ _ _ _ _).mpr
   intro hk
   have hlt:ltP A k L:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   obtain ⟨h,hh,hFrame⟩:=(capScanExact3522 A P right _ _ _ _ _ _ _ _ _ _ _ _).mp hPrev (lt_le A _ _ hlt)
   obtain ⟨ho,hR⟩:=hRead k h hlt hh
   cases hr:right
   · simp only [hr,Bool.false_eq_true,if_false] at hh hTable
     have hK:ltP A k h0:=lt_le_trans A C _ _ _ hlt (hLower hr)
     obtain ⟨p,hp⟩:=hK
     have he:h=A.succ p:=add_cancel_left A C _ _ k (hh.trans hp.symm)
     subst h
     have hm:moveI M (A.succ p) p (num M 0):=Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P])⟩
     have hN:=capEchoStep3522 A P raw q b s 0 s 0 hs (by omega) n T origin (A.add start k) ip (A.succ p) p W F
      hTrace hi ho hip hR hFrame hTable hm
     rw [shiftedSucc2989 A P start k] at hN
     refine ⟨p,?_,hN⟩
     rw [succ_add A C,←(C).addS];exact hh
   · simp only [hr,if_true] at hh hTable
     subst h
     have hm:moveI M (A.add h0 k) (A.add h0 (A.succ k)) (num M 2):=
      Or.inr (Or.inr ⟨rfl,by rw [shiftedSucc2989 A P]⟩)
     have hN:=capEchoStep3522 A P raw q b s 0 s 2 hs (by omega) n T origin (A.add start k) ip (A.add h0 k) (A.add h0 (A.succ k)) W F
      hTrace hi ho hip hR hFrame hTable hm
     rw [shiftedSucc2989 A P start k] at hN
     exact ⟨_,rfl,hN⟩
 exact (capScanExact3522 A P right _ _ _ _ _ _ _ _ _ _ _ _).mp
  (expanded_induction A C (capScanD3522 right) ρ hb hstep k0) hk0

#print axioms capEchoStep3522
#print axioms capScanAll3522
end ATG.PAResearch.L3522
